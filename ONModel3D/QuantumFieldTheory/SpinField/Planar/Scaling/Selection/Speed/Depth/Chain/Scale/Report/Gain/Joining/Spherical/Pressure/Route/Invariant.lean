module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Lift

/-! Differentiate the spin and spatial identities on the tuned physical
trajectory. Both identities use the original Fréchet derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route

open Reference Reference.Tuning Reference.Boundary Reference.Locality
open Spherical.Projection (System)
open Filter
open scoped Topology Classical

variable {N n m : ℕ} {a : Schedule} {P : Prefix a}
    {W : ℕ → Type} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Tower W N a.r P.C a.L}
    {I : Type} [Fintype I] {g : Observation.Grid n I}
    {Q : FieldLaw 2} {h : Micro F w g Q}
    {X : Fin (m+1) → Type} [∀ i, Fintype (X i)]
    {V : Fin (m+1) → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C K s δ e d α ε : ℝ} {G : System V X E Z C}
    {J : F →L[ℝ] W 0} {b : F} {B : ∀ i, W i}

set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 140000

namespace Base

variable {t : Reflection h} (r : Base h t b B s)

private theorem chain {U Y : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (I : U ≃ₗᵢ[ℝ] U) (R : Y ≃ₗᵢ[ℝ] Y)
    {f : U → Y} {A : U →L[ℝ] Y} {x : U} (hd : HasFDerivAt f A x)
    (he : ∀ᶠ z in 𝓝 x, R (f z) = f (I z)) (hx : I x = x) (v : U) :
    R (A v) = A (I v) := by
  let L : U →L[ℝ] U := I.toContinuousLinearEquiv.toContinuousLinearMap
  let H : Y →L[ℝ] Y := R.toContinuousLinearEquiv.toContinuousLinearMap
  have h₁ : HasFDerivAt f A (I x) := hx.symm ▸ hd
  have h₂ : H.comp A = A.comp L := (H.hasFDerivAt.comp x hd).unique
    ((h₁.comp x L.hasFDerivAt).congr_of_eventuallyEq he)
  exact DFunLike.congr_fun h₂ v

include r

theorem sign_field (i : ℕ) (hi : i ≤ N) : w.sign i (B i) = B i := by
  induction i with
  | zero =>
    rw [← r.initial,h.parity _ (r.size.trans (le_add_of_nonneg_right P.radius.le)),r.fixed]
  | succ i ih =>
    have hh := Nat.le_of_succ_le hi
    rw [r.layer i hi,w.symmetry i hi _
      ((r.bound i hh).1.trans (le_add_of_nonneg_right P.radius.le)),ih hh]

theorem spin_low (y : F) (hy : h.sign y = -y) : w.sign 0 (h.D b y) = -h.D b y :=
  Tuning.odd (h.regular.first _ (r.size.trans (le_add_of_nonneg_right P.radius.le)))
    (h.parity_near r.size) r.fixed hy

theorem spin_field (i : ℕ) (hi : i < N) (y : W i) (hy : w.sign i y = -y) :
    w.sign (i+1) (w.D i (B i) y) = -w.D i (B i) y := by
  have hx := (r.bound i hi.le).1
  refine Tuning.odd ((w.regular i hi).first _ (hx.trans (le_add_of_nonneg_right P.radius.le)))
    ?_ (r.sign_field i hi.le) hy
  filter_upwards [continuous_norm.continuousAt.eventually_le_const
    (hx.trans_lt (lt_add_of_pos_right _ P.radius))] with x h'
  exact w.symmetry i hi x h'

theorem turn_field (i : ℕ) (hi : i ≤ N) : t.field i (B i) = B i := by
  induction i with
  | zero =>
    rw [← r.initial,t.input _ (r.size.trans (le_add_of_nonneg_right P.radius.le)),r.mirror]
  | succ i ih => rw [r.layer i hi,t.step,ih (Nat.le_of_succ_le hi)]

theorem mirror_low (y : F) : t.field 0 (h.D b y) = h.D b (t.low y) := by
  refine chain t.low (t.field 0)
    (h.regular.first _ (r.size.trans (le_add_of_nonneg_right P.radius.le))) ?_ r.mirror y
  filter_upwards [continuous_norm.continuousAt.eventually_le_const
    (r.size.trans_lt (lt_add_of_pos_right _ P.radius))] with x h'
  exact t.input x h'

theorem mirror_field (i : ℕ) (hi : i < N) (y : W i) :
    t.field (i+1) (w.D i (B i) y) = w.D i (B i) (t.field i y) :=
  chain (t.field i) (t.field (i+1)) ((w.regular i hi).first _
    ((r.bound i hi.le).1.trans (le_add_of_nonneg_right P.radius.le)))
    (.of_forall (t.step i)) (r.turn_field i hi.le) y

end Base

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route
end
