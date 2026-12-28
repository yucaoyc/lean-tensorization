module

public import Tensorization.RelativeEntropy.RandomUnitary
public import Tensorization.RelativeEntropy.FKM.Extraction

@[expose] public section

namespace Tensorization

/-- The finite random-unitary data and strict maximally entangled output-entropy
inequality used in `eqn::hastings` of arXiv:2608.13204. The conjugate channel is
the entrywise conjugate Kraus channel constructed from the same finite probability
ensemble. -/
structure HastingsWitness where
  N : ℕ
  N_pos : 0 < N
  data : RandomUnitaryData N
  strict : vonNeumannEntropy
    ((data.channel.tensor data.channel.conjugate).apply (maximallyEntangled N)) <
      2 * minOutputEntropy data.channel

namespace External.Hastings

/-- Hastings' minimum-output-entropy nonadditivity existence theorem, restricted
to exactly the conclusion cited as `eqn::hastings` in arXiv:2608.13204.
This is proved internally from the expanded Fukuda--King--Moser argument;
no external Hastings assumption remains. Unitality, equality of conjugate
minimum output entropies, the divergence comparison, positivity of `C`, and all
later estimates are proved separately as downstream results. -/
theorem hastings_nonadditivity : Nonempty HastingsWitness := by
  obtain ⟨N, hN, data, hdata⟩ := Tensorization.FKM.exists_hastings_data
  exact ⟨⟨N, hN, data, hdata⟩⟩

end External.Hastings

end Tensorization
