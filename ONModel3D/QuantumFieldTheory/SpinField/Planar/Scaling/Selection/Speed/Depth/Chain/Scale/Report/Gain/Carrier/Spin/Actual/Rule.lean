module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Micro
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Reported
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Margin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One update of an actual report is a coarse sensor for the common
rule. If the rule reads only the inner letters of a block, the new
letter keeps a fixed fraction of its cell free. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset
open Critical Meet Reference
open Recovery.Layer.Band.Tree (one combine child)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

/-- Letters which are not read are summed out. -/
theorem marginal_sum {I J B : Type} [Fintype I] [Fintype J] [Fintype B] {c : J → I}
    (hc : Function.Injective c) (p : I → Law B) (F : (J → B) → ℝ)
    {u₁ : Fintype (I → B)} {u₂ : Fintype (J → B)} :
    ∑ w : I → B, (∏ i, (p i).mass (w i))*F (w ∘ c) =
      ∑ y : J → B, (∏ j, (p (c j)).mass (y j))*F y := by
  obtain rfl : u₁ = Pi.instFintype := Subsingleton.elim _ _
  obtain rfl : u₂ = Pi.instFintype := Subsingleton.elim _ _
  let _ : Fintype ↑(Set.range c) := Subtype.fintype fun i => i ∈ Set.range c
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range c) fun _ => B
  let r := Equiv.ofInjective c hc
  let s : (J → B) ≃ ({i // i ∈ Set.range c} → B) := Equiv.arrowCongr r (Equiv.refl B)
  rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type,← Equiv.sum_comp s]
  refine sum_congr rfl fun y _ => ?_
  have h₁ (v : {i // i ∉ Set.range c} → B) (i : {i // i ∈ Set.range c}) :
      e.symm (s y,v) i.val = s y i := dite_eq_left i.property
  have h₂ (v : {i // i ∉ Set.range c} → B) (i : {i // i ∉ Set.range c}) :
      e.symm (s y,v) i.val = v i := dite_eq_right i.property
  have h₃ (v : {i // i ∉ Set.range c} → B) : e.symm (s y,v) ∘ c = y := by
    funext j
    have h := h₁ v (r j)
    exact h.trans (congrArg y (r.symm_apply_apply j))
  have h₄ (v : {i // i ∉ Set.range c} → B) : ∏ i, (p i).mass (e.symm (s y,v) i) =
      (∏ j, (p (c j)).mass (y j))*∏ i : {i // i ∉ Set.range c}, (p i.val).mass (v i) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ Set.range c)]
    congr 1
    · refine Eq.trans ?_ ((Equiv.prod_comp r fun i => (p i.val).mass (e.symm (s y,v) i.val)).symm.trans ?_)
      · exact prod_congr (Finset.ext fun i => by simp only [mem_univ]) fun i _ => rfl
      refine prod_congr rfl fun j _ => ?_
      rw [h₁]
      exact congrArg (fun b => (p (c j)).mass b) (congrArg y (r.symm_apply_apply j))
    · exact prod_congr rfl fun i _ => by rw [h₂]
  simp only [h₃,h₄]
  rw [← sum_mul,← mul_sum]
  have h₅ := (Law.array fun i : {i // i ∉ Set.range c} => p i.val).total
  change ∑ v : {i // i ∉ Set.range c} → B, ∏ i, (p i.val).mass (v i) = 1 at h₅
  rw [h₅,mul_one]

variable {B : Type} [Fintype B] {m ℓ : ℕ}

theorem coarse_one {K : Channel (width m) B} (hc : Mixing.Interior K)
    (P : Recovery.Letter.Sensor B 0 ℓ) :
    Coarse (reader P) K (reader (one P m (Terminal.rule hc)).output) := by
  intro σ i a
  change (((Law.array fun d => P.read σ (child m i d)).bind (Terminal.rule hc i)).mass a) =
    (((Law.array fun j : ↥K.cell => P.read σ (width m • i+j.val)).bind K.rule).mass a)
  rw [Law.bind_mass,Law.bind_mass]
  exact marginal_sum (c := Terminal.cell hc)
    (fun x y h => Subtype.ext (congrArg (fun z : ↥(box m) => z.val) h))
    (fun d => P.read σ (child m i d)) fun y => (K.rule y).mass a

private theorem place {c x : Site} {L : ℕ} :
    x ∈ StatisticalMechanics.move c (box L) ↔ ∀ k, |x k-c k| ≤ (L:ℤ) := by
  rw [Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,← mem_box_norm,
    StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff]
  simp only [Pi.sub_apply,abs_le]

/-- A rule which reads the inner letters only. -/
def Central (m r : ℕ) (T : Site → Word B m → Law B) : Prop :=
  ∀ i w v, (∀ x : ↥(box m), x.val ∈ box (m-r) → w x = v x) → T i w = T i v

theorem inner_one {r : ℕ} (hr : r ≤ m) {T : Site → Word B m → Law B} (hT : Central m r T)
    (P : Recovery.Letter.Sensor B 0 ℓ) :
    Inner (reader (one P m T).output) (combine m ℓ) (width ℓ*r) := by
  intro i a σ τ he
  let b₀ : B := Classical.choice (P.read σ 0).nonempty
  let c (x : ↥(box (m-r))) : ↥(box m) := ⟨x.val,Critical.Cut.box_subset (Nat.sub_le _ _) x.property⟩
  have hc : Function.Injective c := fun x y h =>
    Subtype.ext (congrArg (fun z : ↥(box m) => z.val) h)
  let extend (y : ↥(box (m-r)) → B) (x : ↥(box m)) : B :=
    if h : x.val ∈ box (m-r) then y ⟨x.val,h⟩ else b₀
  have hval (ω : Ω) : ((one P m T).output.read ω i).mass a =
      ∑ y : ↥(box (m-r)) → B, (∏ j, (P.read ω (child m i (c j))).mass (y j))*
        (T i (extend y)).mass a := by
    change (((Law.array fun d => P.read ω (child m i d)).bind (T i)).mass a) = _
    rw [Law.bind_mass]
    refine Eq.trans (sum_congr rfl fun w _ => ?_)
      (marginal_sum hc (fun d => P.read ω (child m i d)) fun y => (T i (extend y)).mass a)
    refine congrArg (_*·) (congrArg (fun L : Law B => L.mass a) (hT i w _ fun x hx => ?_))
    change w x = if h : x.val ∈ box (m-r) then (w ∘ c) ⟨x.val,h⟩ else b₀
    rw [dite_eq_left hx]
    rfl
  change ((one P m T).output.read σ i).mass a = ((one P m T).output.read τ i).mass a
  rw [hval,hval]
  refine sum_congr rfl fun y _ => congrArg (·*_) (prod_congr rfl fun j _ => ?_)
  refine P.support _ (y j) fun x hx => he x ?_
  have hx' := place.mp hx
  have hj := (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff j.val (m-r)).mp j.property
  refine place.mpr fun k => ?_
  have h₁ := hx' k
  have h₂ : |j.val k| ≤ ((m-r:ℕ):ℤ) := abs_le.mpr (hj k)
  have h₃ : (Stress.Fixed.Construction.Mesh.Root.Block.center 0 ℓ (child m i (c j))) k =
      (width ℓ:ℤ)*((width m:ℤ)*i k+j.val k) := by
    simp [Stress.Fixed.Construction.Mesh.Root.Block.center,child,c,mul_add]
  have h₄ : (width (combine m ℓ) • i) k = (width ℓ:ℤ)*((width m:ℤ)*i k) := by
    rw [Recovery.Layer.Band.Tree.width_combine]
    simp [mul_assoc]
  rw [h₃] at h₁
  rw [h₄]
  have h₅ : (width ℓ*r:ℕ) ≤ combine m ℓ := by
    unfold combine
    rw [Nat.mul_comm m]
    exact (Nat.mul_le_mul_left _ hr).trans (Nat.le_add_right _ _)
  rw [Nat.cast_sub h₅]
  rw [Nat.cast_sub hr] at h₂
  have h₆ : (combine m ℓ:ℤ) = m*width ℓ+ℓ := by
    unfold combine
    push_cast
    ring
  have h₇ : |(width ℓ:ℤ)*j.val k| ≤ width ℓ*((m:ℤ)-r) := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_left h₂ (Int.natCast_nonneg _)
  have h₈ : x k-(width ℓ:ℤ)*((width m:ℤ)*i k) =
      (x k-(width ℓ:ℤ)*((width m:ℤ)*i k+j.val k))+(width ℓ:ℤ)*j.val k := by ring
  rw [h₈,h₆]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₇).trans_eq ?_)
  push_cast
  ring

open Recovery.Letter Recovery.Letter.Restart Recovery.Layer.Match in
/-- The tagged rule reads the letters at a fixed distance from the face. -/
theorem central_mask {I J A : Type} [Fintype I] [Fintype J] [Fintype A] {ψ : RealTest}
    {f : I → RealTest} {R : Tag.Vector I → Law A} {e : Tag.Gain} {freq : ℝ} {g : J → RealTest}
    {z t : ℝ} {r : ℕ} (h : ∀ a i, Mask.coefficient m (Tag.menu ψ f) g a i ≠ 0 →
      Equator.Window.Prediction.gap 0 i+r ≤ m) :
    Central m r (Mask.update ψ f R e freq g m z t) := by
  intro i w v hw
  unfold Mask.update Draw.step Draw.signals Draw.reading Draw.sample
  refine congrArg _ (funext fun d => sum_congr rfl fun x _ => ?_)
  by_cases hx : Mask.coefficient m (Tag.menu ψ f) g d x.val = 0
  · simp only [hx,zero_mul]
  · rw [hw x]
    have h₁ := h d x.val hx
    refine mem_box_norm.mpr ?_
    rw [← dist_zero_right,← Equator.Window.Prediction.gap_cast]
    exact_mod_cast (show Equator.Window.Prediction.gap 0 x.val ≤ m-r by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
