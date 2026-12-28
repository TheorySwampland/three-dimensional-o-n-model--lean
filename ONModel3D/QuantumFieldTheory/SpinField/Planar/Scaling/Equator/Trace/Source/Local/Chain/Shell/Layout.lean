module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Sheet

/-! The finite box contains every channel touching the core
annulus. The only exceptions are the selected magnetic probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Mesh.Root (Nets Trim)
open Response.Flux (Flat field)
open Response.Root (Contains localTable anchor_error)
open Selection.Observation.Estimate.Discrete.Common
open Stress (position)

namespace Shell

open Response
open Selection.Observation.Estimate.Discrete.Change

open scoped Classical

variable {I : Type} [Fintype I] {N : Nets} {Q h M v d : ℝ} {b : Bool}
    {m n r : ℕ} {w : Nets.Sample} {p : Point 2}

def Includes (N : Nets) (b : Bool) (w : Nets.Sample) (e : I ↪ Index N Q m)
    (n : ℕ) (p : Point 2) (u : ℝ) :=
  ∀ j : Grid.Net.Index N.k Q, Interaction.radius ((mesh n).val • N.point w (b,j.val) - p) ≤ u →
    Sum.inl j ∈ Set.range e

omit [Fintype I] in
theorem core {e : I ↪ Index N ((d+4)/h) m} (hn : 0 < n) (hh : 0 < h)
    (hs : h ≤ 1) (hℓ : N.length b = n*h) (hw : Response.Root.phaseIn b w)
    (hd : 0 ≤ d) (hp : ‖p‖ ≤ d+2) (hm : h*M ≤ 1) (hu : 8*h ≤ v) (hv : v ≤ h*M)
    (he : Includes N b w e n p (100*(h*M))) (i : Site)
    (hi : ‖N.point w (b,i)-Grid.embed (Annulus.center n p)‖ ≤
      40*Annulus.width n v + N.length b/2) :
    ∃ j q, e j = .inl q ∧ q.val = i := by
  have ht : ‖(mesh n).val • N.point w (b,i) - p‖ ≤ 32*v := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
    rw [Annulus.scaled hn]
    have hc := Annulus.center_le n p
    rw [norm_sub_rev] at hc
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Grid.embed (Annulus.center n p)) _).trans
      ((add_le_add hi hc).trans ?_)
    obtain ⟨h₁,h₂⟩ := Annulus.wide hℓ hu
    unfold Annulus.width
    linarith only [h₁, h₂]
  have hx : ‖(mesh n).val • N.point w (b,i)‖ ≤ d+36 :=
    (norm_le_norm_sub_add _ p).trans ((add_le_add ht hp).trans (by linarith only [hv,hm]))
  let q : Grid.Net.Index N.k ((d+4)/h) := ⟨i, Annulus.cell hn hh hs hℓ hw hd hx⟩
  have hr := (Collision.Ring.radius_le_two_norm _).trans
    (mul_le_mul_of_nonneg_left ht zero_le_two)
  obtain ⟨j,hj⟩ := he q (hr.trans (by linarith only [hv,hu,hh]))
  exact ⟨j,q,hj,rfl⟩

theorem layout {e : I ↪ Index N ((d+4)/h) m} {T : Grid.Table (Index N ((d+4)/h) m)}
    (hn : 0 < n) (hh : 0 < h) (hs : h ≤ 1) (hℓ : N.length b = n*h)
    (hw : Response.Root.phaseIn b w) (hd : 0 ≤ d) (hp : ‖p‖ ≤ d+2)
    (hm : h*M ≤ 1) (hu : 8*h ≤ v) (hv : v ≤ h*M)
    (he : Includes N b w e n p (100*(h*M))) (hc : N.Comparable)
    (hr : ∀ x : Site, ‖x-Annulus.center n p‖ ≤ 40*Annulus.width n v → x ∈ box r)
    (ht : ∀ j, Measurable (T.signal j)) (hi : Support.Inside T (mesh n) h)
    (W : Grid.Window) (ν : Grid.Law) :
    Rigid.More.Layout m N W ν r w b (label b e) (ordinary e)
      (sheet N W ν r w b e T) (Annulus.center n p) (Annulus.width n v) := by
  refine ⟨hc, hr, distinct b e, ?_, measurable_sheet W ν r w b e ht,
    fun x j hj => ?_, few e, ?_⟩
  · rintro ⟨t,i⟩ (hb : t = b) y hy hyc
    subst t
    rw [← Grid.norm_embed, Grid.embed_sub] at hyc
    have ht' := (N.mem_footprint.mp hy).2
    rw [norm_sub_rev] at ht'
    obtain ⟨j,q,hj,hq⟩ := core hn hh hs hℓ hw hd hp hm hu hv he i
      ((norm_sub_le_norm_sub_add_norm_sub _ (Grid.embed y) _).trans
        ((add_le_add ht' hyc).trans (add_comm _ _).le))
    exact ⟨j, (mem_ordinary e j).mpr ⟨q,hj⟩, (label_inl b e hj).trans (congrArg (Prod.mk b) hq)⟩
  · rw [sheet, ite_eq_left hj]
  intro i h
  refine ⟨_, ?_, Annulus.diameter hn hℓ (T.pos (e i))⟩
  intro x a
  simp only [sheet, ite_eq_right h]
  exact hi.signal _ _

theorem endpoint {e : I ↪ Index N ((d+4)/h) m} {ν : Grid.Law} {W : Grid.Window}
    {E : ℝ} {J : Type} [Fintype J] (hshell : Rigid.More.Estimated m N b ν W M E)
    (hn : 0 < n) (hh : 0 < h) (hs : h ≤ 1) (hℓ : N.length b = n*h)
    (hw : Response.Root.phaseIn b w) (hd : 0 ≤ d) (hp : ‖p‖ ≤ d+2)
    (hm : h*M ≤ 1) (hu : 8*h ≤ v) (hl : h*M/65536 ≤ v) (hv : v ≤ h*M)
    (he : Includes N b w e n p (100*(h*M))) (hc : N.Comparable)
    (z : Spacing → Spacing) (x : Fin m → Point 2)
    (ht : ∀ j, Measurable ((table N b w W ν z n h ((d+4)/h) x).signal j))
    (T : Grid.Table J) :
    Annulus.Budget (fun η => Height.Endpoint.tv ν (fun j : I × Fin 2 =>
      (table N b (Nets.replaceHeight b w η) W ν z n h ((d+4)/h) x).signal
        (e j.1,j.2)) (Support.inner (mesh n) p v) (Support.exterior T (mesh n) h p v)) E := by
  obtain ⟨r,hr,hr'⟩ := Annulus.room_exists N b w ((d+4)/h)
    (Annulus.center n p) (Annulus.width n v)
  have hvw := Shell.layout hn hh hs hℓ hw hd hp hm hu hv he hc hr' ht
    (inside ν z W hn hh hℓ w _ x) W ν
  have ha := (Annulus.wide hℓ hu).1
  obtain ⟨h₁,h₂⟩ := Annulus.width_range hℓ hl hv
  let A := Support.inner (mesh n) p v
  let B := Support.exterior T (mesh n) h p v
  have htv := hshell r w _ _ _ _ _ h₁ h₂ hvw A B
    (Annulus.inner_le hn ha) (Annulus.exterior_gt hn ha T)
  have hme := (Height.Variation.tv_test ν hvw.measurable A B).comp
    (show Measurable (Height.level N.k N.D) from
      Measurable.of_eval (Height.measurable_level N.k N.D))
  have hi := hme.integrable Height.law.toMeasure
  have eq := refresh hr W ν z n h x e
  dsimp only at eq
  simp only [Function.comp_def, eq] at hi
  simp only [eq] at htv
  exact ⟨fun _ => Height.Endpoint.tv_nonneg .., hi, htv⟩

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
