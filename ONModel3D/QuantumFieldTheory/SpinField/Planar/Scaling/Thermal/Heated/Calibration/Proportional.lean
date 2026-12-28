module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse.Relative

/-! Clustering without a common unit. A global factor in one
nonempty even degree gives a possibly different global factor at
degree two. The two calibrated readings need only be nonzero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration

open Critical Critical.Interaction Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open Equator.Rigid.Reflect (channel)
open Stress.Fusion.Charge (signs)
open FirstZero.Ball (Analytic)
open Reheat.Sparse (Tracks Patch Read Relative Observes Multiple)

variable {m n : ℕ} {A B : ℕ → Kernel 2} {K L : Kernel 2}
    {P Q : FieldLaw 2} {M N : MomentFamily 2} {U V : JointDistribution 2 (Fin 2)}
    {f g : Config 2 (m+m) → ℕ → ℝ} {W : Set (Config 2 (m+m))}
    {r s : ℕ → ℝ} {d : ℝ}
    (hr : Reconstructs P M U) (hk : RepresentsSeparated M K)
    (ht : Reconstructs Q N V) (hl : RepresentsSeparated N L)
    {v : Config 2 2} {a : Fin 2 → Fin 2} (hi : Function.Injective v)
    (hu : K 2 a v ≠ 0) (hv : L 2 a v ≠ 0)

include hr hk ht hl hi hu

theorem remove (h : Multiple K L (n+2) d) :
    Multiple K L n (d * L 2 a v / K 2 a v) := by
  intro l x hx
  rw [div_mul_eq_mul_div,eq_div_iff hu,h.product hr hk ht hl l a hx hi]
  ring

theorem reduce (h : Multiple K L (m+m) d) (hm : 1 ≤ m) : ∃ e, Multiple K L 2 e := by
  induction m, hm using Nat.le_induction generalizing d with
  | base => exact ⟨d,h⟩
  | succ m _ ih =>
    rw [show m.succ+m.succ = m+m+2 by omega] at h
    exact ih (remove hr hk ht hl hi hu h)

include hv

theorem proportional (ha : Tracks A K) (hb : Tracks B L) (hk' : Analytic K) (hl' : Analytic L)
    (h : Relative W f g) (hf : Observes A r f) (hg : Observes B s g)
    (hw : Patch W) (hm : 1 ≤ m) : ∃ e, Multiple K L 2 e := by
  obtain ⟨y,hy,hne⟩ := hw.nonzero hb ht hl hl' hi hv hm
  have hd : Read K L m (channel K (signs m m) y / channel L (signs m m) y) := by
    refine ⟨W,hw,fun x hx => ?_⟩
    have he := (h.le ha hb hf hg hw hx hy).antisymm (h.le ha hb hf hg hw hy hx)
    rw [div_mul_eq_mul_div,eq_div_iff hne]
    exact he
  exact reduce hr hk ht hl hi hu (hd.multiple hk' hl' ha hb) hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration
