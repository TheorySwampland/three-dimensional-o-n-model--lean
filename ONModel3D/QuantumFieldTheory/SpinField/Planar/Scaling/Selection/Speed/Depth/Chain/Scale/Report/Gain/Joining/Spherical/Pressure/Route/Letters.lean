module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Ready

/-! Build the localized controller from the verified column reader,
using the same odd tangent for all smooth cuts and all tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route

open Reference Reference.Tuning Reference.Boundary Reference.Locality
open Spherical.Projection (System)
open Filter
open scoped Topology Classical

variable {N m : ℕ} {a : Schedule} {P : Prefix a}
    {W : ℕ → Type} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Tower W N a.r P.C a.L}
    {I : Type} [Fintype I] {χ : Atlas.Resolution} {O : Atlas.Instrument χ I}
    {Q : FieldLaw 2} {h : Micro F w (O.grid N) Q}
    {X : Fin (m+1) → Type} [∀ i, Fintype (X i)]
    {V : Fin (m+1) → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C K s δ e d α ε : ℝ} {G : System V X E Z C}
    {J : F →L[ℝ] W 0} {b : F} {B : ∀ i, W i}

set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 140000

variable {t : Reflection h} {u : G.Action} {H M τ : ℝ} {p : Seminorm ℝ (SpinTest 2)}
    {A : Z → F ≃L[ℝ] F} {T : Z → ∀ i, W i ≃L[ℝ] W i}

structure Letters (q : Lift h G J (-1) α) (u : G.Action) (H τ : ℝ) where
  column : Fin (χ.count N) → I → (X 0 → E) →L[ℝ] ℝ
  price : ∀ i j, ‖column i j‖ ≤ H
  z : Fin (χ.count N) → Z
  x : Fin (χ.count N) → X 0
  shift : ∀ i j, G.r (z j) 0 (x i) = Pressure.shift χ τ N i j
  entry : ∀ i j, ∃ A : E →L[ℝ] ℝ, ∀ y : X 0 → E, column i j y = A (y (x i))
  original : ∀ i j y, h.read (q.input y) i j = column i j y
  symmetry : ∀ i j y, column (χ.pair N i) j (u.low 0 y) = column i j y

namespace Lift

variable (q : Lift h G J (-1) α) (r : Base h t b B s)
    (y : Field h t) (l : Letters q u H τ)
    (weights : q.Weights A T) (respect : Respects q u t)
    (hp : Perturb G (q.inlet b) (q.tangent B) (a.ρ^2) K s e)
    (k : Response.Margin C K a.r (a.ρ^2) s δ e)

def localized
    (hα : 0 < α) (hm : 0 ≤ M)
    (hY : ∀ f, p f ≤ 1 → ∀ i ≤ N, ‖y.flow i f‖ ≤ M * α^(N-i))
    (hT : ∀ j f, p f ≤ 1 → ∀ i : Fin (m+1),
      ‖T (l.z j) i.val (y.flow i.val (χ.cut N j f))‖ ≤ M * α^(N-i.val)) :
    Localized u.balanced.chain (q.inlet b) (q.tangent B) (a.ρ^2) C δ I p χ N τ H M :=
  Pressure.project hp k u (q.normalized y) l.column (q.next y hα)
    (fun f hf => q.total y hα hm (hY f hf)) l.price l.z
    (fun j f hf => q.localize y weights hα hm (l.z j) (hT j f hf))
    l.x l.shift l.entry (q.inlet_turn r respect) (q.tangent_turn r respect)
    (q.reversed y respect) l.symmetry

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route
end
