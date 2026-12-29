module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Core

/-! The stationary channel obeys exact single-site insertion and deletion identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Submodule
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {S T : Finset Site} {i : Site}
open Meet.Reading.Orbit (source step)

omit [Fintype A] in
theorem cut_commute (S T : Finset Site) (x : ↥S → A) (y : ↥T → A) (f : Hilbert q) :
    cut S x (cut T y f) = cut T y (cut S x f) := by
  apply MeasureTheory.Lp.ext
  filter_upwards [cut_ae S x (cut T y f),cut_ae T y (cut S x f),cut_ae S x f,cut_ae T y f]
    with z h₁ h₂ hx hy
  rw [h₁,h₂,hx,hy]
  split <;> simp

theorem cut_insert (h : i ∉ S) (x : ↥({i} : Finset Site) → A) (y : ↥S → A) :
    cut {i} x ((Hilbert.tests q).word S y) =
      (Hilbert.tests q).word (insert i S) (adjoin i S x y) := by
  rw [← cut_one S y,← cut_one (insert i S) _,cut_commute,insert_cut h]

variable [Nonempty A] {b : ℕ} {K : Channel b A} (hk : K.push q = q)

theorem cut_law (S : Finset Site) (x : ↥S → A) (f : Hilbert q) :
    (source hk).law (cut S x f) = ⟪(Hilbert.tests q).word S x,f⟫ := by
  change ⟪(Hilbert.tests q).one,cut S x f⟫ = _
  rw [← cut_inner,cut_one]

theorem inner_average (S : Finset Site) (x : ↥S → A) (f : Hilbert q) :
    ⟪(Hilbert.tests q).word S x,f⟫ = entries q S x * (source hk).average S x f :=
  (mul_inv_cancel_left₀ ((source hk).positive S x).ne' _).symm

theorem pull_law (S : Finset Site) (x : ↥S → A) (f : Hilbert q) :
    (source hk).law ((indicator q).pull K S x f) =
      ∑ y, (K.block S y).mass x * ⟪(Hilbert.tests q).word (K.support S) y,f⟫ := by
  simp only [Action.Mask.pull,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,smul_eq_mul]
  exact sum_congr rfl fun y _ => congrArg ((K.block S y).mass x * ·) (cut_law hk _ _ _)

theorem transfer (S : Finset Site) (x : ↥S → A) (f : Hilbert q) :
    ⟪(Hilbert.tests q).word S x,step hk f⟫ = (source hk).law ((indicator q).pull K S x f) := by
  rw [inner_average hk,pull_law hk]
  have he : (source hk).average S x (step hk f) = Reverse.average K q S (source hk) x f :=
    Reverse.report (source hk) hk S x f
  rw [he,Reverse.pair S (source hk) hk (source hk)]
  refine sum_congr rfl fun y _ => ?_
  rw [inner_average hk,Reverse.joint,mul_comm (entries q (K.support S) y),mul_assoc]

theorem insertion (i : Site) (x : ↥({i} : Finset Site) → A) (f : Hilbert q) :
    condition q i (cut {i} x (step hk f)) =
      condition q i (step hk ((indicator q).pull K {i} x f)) := by
  refine condition_eq fun S h y => ?_
  rw [← cut_inner,cut_insert h,transfer hk,insert_pull K h,transfer hk]

theorem deletion {i j : Site} (h : ∀ S : Finset Site, j ∉ S → i ∉ K.support S) (f : Hilbert q) :
    condition q j (step hk (condition q i f)) = condition q j (step hk f) := by
  refine condition_eq fun S hj y => ?_
  rw [transfer hk,transfer hk,pull_law hk,pull_law hk]
  exact sum_congr rfl fun x _ => by rw [condition_inner (h S hj)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
