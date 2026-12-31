module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Prices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At each large radius choose one central reading for all larger magnetic lengths. It is shared by both members of the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open Equator.Quiet.Profile.Primitive (Control)
open QFTInfra.Foundation (radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair)
open Expansion (affine)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}
variable {k p q : ℕ} {η T : ℝ} {P : LengthPair}

def Balance (P : LengthPair) (d η : ℝ) (N q : ℕ) :=
  ∃ M > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∃ W : Point 2 → ℝ,
    ∀ T > (0:ℝ), R^N ≤ T^(1/d) →
    ∀ y : Point 2, (R^q)⁻¹ ≤ ‖y‖ → radius y ≤ R →
      |scaled P d T y-W y| ≤ M*(R^(N+8))⁻¹*shape η (radius y)

theorem balance (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hd : d ∈ Icc 2 3) (hc : Dilates (Optics.result A φ d))
    (ht : Charts d H) (ha : Contact (F := F) (a := a) A φ U H η B) (hB : 1 ≤ B)
    (hs : Screens u F floor) (hM : 1 ≤ M) (hb : Bills u F a l H M σ)
    (hk : k+20 ≤ N) (hp : Paths d D H n k)
    (hv : Variation (F := F) (a := a) A φ H D n (N+8) q) :
    Balance (Optics.result A φ d) d η N q := by
  obtain ⟨K,hK,hv'⟩ := hv
  obtain ⟨J,hJ,R₀,h₀,hj⟩ := revision h A hM hb hs (N+8+q*8)
  refine ⟨2*B+J+K*(1+2*B),by positivity,?_⟩
  filter_upwards [hp,hv',eventually_ge_atTop R₀] with R h₁ h₂ h₃
  have hR := h₀.trans h₃
  have hr : 1 ≤ R := by linarith only [hR]
  have hs' : (R^q)⁻¹ ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hr)⟩
  obtain ⟨f,hf⟩ := h₁
  refine ⟨fun y => compactPair A φ f 0 0 y,?_⟩
  intro T hT hl y hy hy'
  let L := T^(1/d)
  have hz := norm_pos_iff.mp (hs'.1.trans_le hy)
  have hn : ‖y‖ ≤ R := (Collision.norm_le_radius y).trans hy'
  have ht' : R^k ≤ L := (pow_le_pow_right₀ hr (by omega : k ≤ N)).trans hl
  obtain ⟨g,t,hg,path,hfg,he⟩ := hf L ht' y hn
  obtain ⟨_,hl',_,hu,_⟩ := powers hR hl hk hg
  have hL : 1 ≤ L := (one_le_pow₀ hr).trans hl
  have ht₀ := ht L hL y (by nlinarith only [hr,hy',hl'])
  have hv₀ := path.test (t/2) (by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hu,inv_le_one_of_one_le₀ hr])
  have hmid := hj R h₃ _ hs' hv₀ ht₀.zero ⟨hy,hn⟩ hfg (fun p hp' =>
    ⟨positive hd hL (by simp [radius]) (by linarith only [hp',hl',hL]),he p hp'⟩)
  rw [truncate_price hr] at hmid
  have hw := shape_ge η (radius y)
  have hvar := h₂ path hy (2*B*shape η (radius y))
    (one_le_mul_of_one_le_of_one_le (by linarith only [hB]) hw)
    (fun _ hw' => path.diff ha hz hw') t hu
  rw [inner hc hT d hz]
  exact compare_price hR hl hk hg hB hw hJ hK (optical h ha ht₀ hL hz hy') hmid hvar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
