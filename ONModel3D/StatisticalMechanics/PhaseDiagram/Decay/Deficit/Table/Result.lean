module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Smooth.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric.Norm
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Third
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Four
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Posterior

/-! The combinatorial part of the fourth-order deficit, section 四 of
research/phase-diagram/work/deficit.md. It does not depend on the model.

* `Rank.rank_pair`: the rank of the constraints with nine directions, positive/rankgraph.md (1).
* `Position.position_sum`: the sum over the positions, positive/rankgraph.md (2).
* `Layer.layer_charge_paired`, `Layer.layer_sum`: the charge of the layers, positive/rankgraph.md (3).
* `Smooth.smoothing`: the smoothing weights, positive/branching.md (3).
* `Moment.polynomial_moment`, `Moment.history_moment`: positive/polynomial.md (2) and (6).
* `Symmetric.symmetric_power`, `Symmetric.derivative_square_le`: slow/stitch.md (8) and (9).
* `Partition`: cumulants, Appell tables and tables corrected to the third order.
  `expo_cumulant`, `mean_pair`, `gram_bound`, `gram_four` are the algebra and the mixed means,
  slow/stratum.md (2); `meanTable_change`, `mean_third_bound` are slow/stitch.md (10) and (2);
  `linearOn_cond`, `linearOn_kept` apply them to the posteriors of a protocol. -/
