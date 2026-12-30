module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Vector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Strong plane readings at all heights past a fixed multiple of
the support radius. No radial estimate enters this step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open Filter Set MeasureTheory
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced borel Local distance)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Delete.Exterior (radius_limit)
open Equator.Peak.Wall.Width (Reading)
open scoped Topology InnerProductSpace

variable {u : Ultrafilter ℕ} {N r q : ℕ → ℕ} {X Y : ℕ → Observable} {a b s t D M : ℝ}
    {P : Fiber} {C : Frame P (u : Filter ℕ)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : P.E →ₗᵢ[ℝ] H} {p : ℝ → H →L[ℂ] H} {x y : H}

open Thermal.Exclusion.Detection.Mixing (project factor)
open Thermal.Exclusion.Detection.Positive.Cross (previous stepped)
open Thermal.Exclusion.Delete.Exterior (Motion plate_limit)
open Equator.Peak.Wall.Width (Evolution signed_local)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow)

structure Planes (C : Frame P (u : Filter ℕ)) (N : ℕ → ℕ)
    (j : P.E →ₗᵢ[ℝ] H) (p : ℝ → H →L[ℂ] H) : Prop where
  top : Tendsto N u atTop
  reads : ∀ {r : ℕ → ℕ} {b : ℝ} {X : ℕ → Observable} {M t : ℝ},
    0 < b → Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b) → 0 < M → Priced ↑u r X M → 32*b ≤ t →
    ∃ y : H, Reading C N j X t y ∧ ∀ s ≥ t, Reading C N j X s (p (s-t) y)

theorem planes [CompleteSpace P.E] {S : Motion P} {J : Conjugation H}
    {l : Flow (UniqueCFT.Geometry.Wedge.Motion H)}
    (he : Evolution C S N j J l p) (hn : Tendsto N u atTop) (ht : Current.BoundedTwist)
    (hl : ∀ b > (0:ℝ), ∀ r : ℕ → ℕ, Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b) →
      Local C r (fun i => distance (r i) 4)) :
    Planes C N j p := by
  refine ⟨hn,?_⟩
  intro r b X M t hb hr hM hx hbt
  have hr₂ : ∀ᶠ i in u, 2 ≤ r i := by
    filter_upwards [stepped hb (previous hn hb hr)] with i hi
    omega
  have hp : ∀ᶠ i in u, 8*r i < distance (r i) 4 := by
    filter_upwards [hr₂] with i hi
    unfold distance
    omega
  obtain ⟨A,hA,hv⟩ := hx.bound ht hr₂ hp hM
  obtain ⟨η,_,hη⟩ := project C hA.le hv
  have hs := hη.strong (signed_local (hl _ hb _ hr) ht hr₂ hp hM hx)
  have hw : Reading C N j X (32*b) (j η) := by
    refine ⟨η,rfl,fun q hq => ?_⟩
    have hd := plate_limit hr 4
    rw [show factor 4 = 32 by norm_num [factor]] at hd
    have ha := (Motion.stable ht hn hb (by linarith : 9*b < 32*b) hr hq hd hM hx).add hs
    rw [add_zero] at ha
    exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _) ha
  have h := hw.later he hn hr hx (by linarith) (by positivity) hbt
  exact ⟨_,h,fun _ ht' => h.later he hn hr hx (by linarith) (by linarith) ht'⟩

theorem Planes.unique_later (g : Planes C N j p) (hb : 0 < b)
    (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b)) (hM : 0 < M)
    (hx : Priced ↑u r X M) (hbt : 32*b ≤ t) (hy : Reading C N j X t y)
    (hts : t ≤ s) : Reading C N j X s (p (s-t) y) := by
  obtain ⟨y',hy',h⟩ := g.reads hb hr hM hx hbt
  rw [hy.unique hy' g.top (by linarith)]
  exact h s hts

theorem inner_plane (h : Reading C N j X t x) (hq : Tendsto (fun i => (q i:ℝ)/N i) u (𝓝 t))
    (z : P.E) : Tendsto (fun i => ⟪borel (q i) (X i),C.lift i z⟫_ℝ)
      u (𝓝 (⟪x,j z⟫_ℂ).re) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  change Tendsto _ _ (𝓝 ⟪x,j z⟫_ℝ)
  obtain ⟨w,rfl,hw⟩ := h
  rw [j.inner_map_map]
  have ht := (hw q hq).mul (C.norm z)
  rw [zero_mul] at ht
  refine (C.product w z).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht)
  rw [Real.dist_eq,← inner_sub_left,dist_comm,dist_eq_norm]
  exact abs_real_inner_le_norm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
