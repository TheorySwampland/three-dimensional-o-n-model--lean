module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Letters

/-! The physical singleton array itself supplies the microscopic target.
The normalized response is taken on exactly the prescribed prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route

open Reference Reference.Tuning Reference.Boundary Reference.Locality
open Spherical.Projection (System)
open Filter
open Reference.Intermediate (stop)
open scoped Topology Classical

variable {N : ℕ} {a : Schedule} {P : Prefix a}
    {W : ℕ → Type} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Tower W N a.r P.C a.L}
    {I : Type} [Fintype I] {χ : Atlas.Resolution} {O : Atlas.Instrument χ I}
    {Q : FieldLaw 2} {h : Micro F w (O.grid N) Q}
    {X : Fin (stop P.k N+1) → Type} [∀ i, Fintype (X i)]
    {V : Fin (stop P.k N+1) → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C K s δ e d α ε : ℝ} {G : System V X E Z C}
    {J : F →L[ℝ] W 0} {b : F} {B : ∀ i, W i}

set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 140000

variable {t : Reflection h} {u : G.Action} {H M τ : ℝ} {p : Seminorm ℝ (SpinTest 2)}
    {A : Z → F ≃L[ℝ] F} {T : Z → ∀ i, W i ≃L[ℝ] W i}

namespace Lift

variable (q : Lift h G J (-1) (a.u d)) (r : Base h t b B s)
    (y : Field h t) (l : Letters q u H τ)
    (weights : q.Weights A T) (respect : Respects q u t)
    (hp : Perturb G (q.inlet b) (q.tangent B) (a.ρ^2) K s e)
    (k : Response.Margin C K a.r (a.ρ^2) s δ e)
    [∀ i, CompleteSpace (V i)] [CompleteSpace E]
    {L : ℝ} {polynomial : SpinTest 2 → ℝ}

include weights respect hp k r

theorem fits (hα : 0 < a.u d) (hm : 0 ≤ M)
    (hY : ∀ f, p f ≤ 1 → ∀ i ≤ N, ‖y.flow i f‖ ≤ M * (a.u d)^(N-i))
    (hT : ∀ j f, p f ≤ 1 → ∀ i : Fin (stop P.k N+1),
      ‖T (l.z j) i.val (y.flow i.val (χ.cut N j f))‖ ≤ M * (a.u d)^(N-i.val))
    (hd : a.d₀ ≤ d)
    (hn : ∀ j ≤ N, (w.count j : ℝ) ≤ a.N * (a.b^3)^(N-j))
    (hk : Response.price C δ * M ≤ L * a.ε)
    (ha : L ≤ P.A)
    (hu : L*size a.ε (a.u d) N 0 ≤ a.r)
    (hG : P.C*L^2 + 0 ≤ a.H) (hM : 0 ≤ P.M) (hD : 0 ≤ a.D)
    (hpair : ∀ i, h.read b (χ.pair N i) = h.read b i)
    (hbound : ∀ i j, |h.read b i j| ≤ O.budget)
    (he : Location.coefficient I O.B H C δ M ≤ a.D)
    (hcount : (χ.count N:ℝ) ≤ a.N * (a.b^3)^N)
    (hz : ∀ f, p f ≤ 1 → w.Z 0 (y.flow 0 f) = polynomial f)
    (hsmall : M ≤ (P.C-1)*a.ε) :
    ∃ x : Sample O N, x.Fits a Q p d τ polynomial ∧ x.b = h.read b := by
  let z := q.localized r y l weights respect hp k hα hm hY hT
  obtain ⟨c⟩ := z.odd.controller
  let x : Sample O N :=
    { b := h.read b
      L := z.split.link c (a.u d ^ N)
      pair := hpair
      bound := hbound
      support := by
        intro i j k f hf
        refine z.split.supported c _ _ _ _ _ ?_
        change z.Y (χ.cut N j f) = 0
        rw [hf,map_zero]
      reflect := z.split.reflect c z.mirrored _ }
  have hb : 0 ≤ (O.grid N).B := (O.uniform N).symm ▸ O.nonneg
  refine ⟨x,r.toTuned.fitted z.split c (q.sector r) hd hn q.minus l.original hk
    (hk.trans (mul_le_mul_of_nonneg_right ha P.amplitude.le)) hu hG hM hD hb
    (O.uniform N).le he hcount ?_,rfl⟩
  intro f hf
  simp only [z.total_eq]
  refine ⟨fun i => y.flow i f,y.flow 0 f,hz f hf,y.sign f 0 (Nat.zero_le _),?_,
    y.layer f,?_,q.extends_sector y r hα f⟩
  · rw [sub_self,norm_zero,zero_mul]
  intro i hi
  rw [size,← mul_assoc]
  exact (hY f hf i hi).trans (mul_le_mul_of_nonneg_right hsmall (pow_nonneg hα.le _))

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route
end
