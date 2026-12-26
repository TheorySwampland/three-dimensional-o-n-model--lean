module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare.Scale
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Small
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Range
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Window
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess.Definition

/-! A common range of parameters for the finite-mesh rotation, the annular comparison and the entropy estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime

def C (β t : ℝ) := (Rare.D β + 1000) * Real.sqrt (Real.log (2 / t))
def b (t : ℝ) := t ^ (0.00002 : ℝ)
def R (β t : ℝ) := C β t * Real.sqrt (b t)
def L (t : ℝ) := (0.00001 : ℝ) * Real.log (2 / t)

structure Small (β t : ℝ) : Prop where
  pos : 0 < t
  half : t < 1 / 2
  center : 1 ≤ C β t
  time : 0 < b t
  unit : b t ≤ 1
  radius : 0 < R β t
  lambda : 0 < L t
  word : Word.Small t
  growth : 2 * C β t ≤ t ^ (-0.00001 : ℝ)
  floor : Word.floorSize t ≤ Spot.size (C β t)
  power : b t * C β t ^ 8 ≤ 1 / 256
  window : Difference.Window (b t) (2 * C β t) (R β t)
  hy : t * Real.sqrt (b t) < 1 / 4
  short : Endpoint.cost 1 * b t ≤ 1 / (16 * β)
  buffer : b t ≤ Buffer.threshold β
  cutoff : 2 * Real.exp (-(R β t ^ 2 / (8 * b t))) ≤ 1 / 2
  hexp : Real.exp (Likelihood.L (C β t) (C β t ^ 2) * (2 * R β t)) ≤ 2
  hL : b t * Likelihood.L (C β t) (C β t ^ 2) ≤ 1 / 2097152
  hη : Excess.η (b t) (R β t) ≤ 1 / 2097152
  eta : Excess.η (b t) (R β t) ≤ t
  count : 4 * C β t * Real.exp (L t) ≤ L t * (1 / (2 * b t)) / 192
  leaf : Real.exp (-(1 / (2 * Real.sqrt (b t)))) ≤ t
  tail : Real.exp (-(L t * (1 / (2 * b t)) / 192)) ≤ t
  rare : Rare.constant β * Real.exp (-(Rare.decay β) * C β t ^ 2) ≤ t ^ 60
  log : Rare.constant β ≤ Real.log (2 / t)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime
end
