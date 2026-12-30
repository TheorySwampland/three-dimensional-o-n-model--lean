module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Damping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The nonuniform remainder in the iteration only uses preparations
on one fixed disk. A single family of straightened central tests
suffices, regardless of the original choice of circular frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Set Biarc
open Strong.Opening (frameCharge separate_frame)
open Refined.Cell (Seam)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (conjugate conjugate_commutant)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H} {G : Ground H} {ξ : ℝ → H} {M : Set ℂ → VonNeumannAlgebra H}
    {D F X Y Z : Set ℂ} {a l w c d : ℝ} {f g : Frame}

local notation "𝓜" => planeNet G.net

open Read Filter MeasureTheory Real StatisticalMechanics
open Corner (Circles Rotations)
open NonGaussian (betaChi)
open Loop.Time

def AxialBound (G : Ground H) (l₀ B : ℝ) : Prop :=
  ∀ f : Frame, ∀ a l w : ℝ, |a| ≤ 11 → l ∈ Ioc 0 l₀ → ∀ Y : Set ℂ,
    Display (axial f) a l w ((axial f).disk l) Y →
    let F := planeNet G.net ((axial f).disk l)
    let N := planeNet G.net (arc (axial f) a ∩ (axial f).disk l)
    SlitBound (planeNet G.net (Metric.ball 0 1)) G.vacuum N (join N F.commutant)
      (planeNet G.net Y) B

variable {t : ℕ → ℝ} {V : Filter Light.Index} {U : Ultrafilter ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B C s δ l₀ T : ℝ}

theorem centered (m : Seamless 𝓜) (hr : Rotations G ξ) (hx : ‖ξ T‖ = 1)
    (hl : l ∈ Ioc (0:ℝ) (1/200))
    (hh : ∀ (f : Frame) (Y : Set ℂ), Display (axial f) a l w ((axial f).disk l) Y →
      frameCharge (ξ T) 𝓜 (arc (axial f) a) ((axial f).disk l) Y ≤ ENNReal.ofReal C) :
    Paid (ξ T) 𝓜 l w a C := by
  intro f F Y h
  obtain ⟨e⟩ := Frame.move hr h.anchor (axial_ok f) rfl
  obtain ⟨Z,hZ,h'⟩ := h.move m hx e (e.source T)
    ⟨hl.1,hl.2.trans (by norm_num)⟩ (axial_ok f)
  exact h'.trans (hh f Z hZ)

theorem zone_abs {u : ℝ} (hu : u ∈ zone) : |-u| ≤ 11 :=
  by rw [abs_neg]; exact abs_le.mpr hu

local notation "M₀" => planeNet G.net (Metric.ball (0:ℂ) 1)

theorem reserve [TopologicalSpace.SeparableSpace H] [V.NeBot] (q : Lower.Source G t V)
    (hc : Circles G) (hr : Rotations G ξ) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U)
    (hb : AxialBound G l₀ B) (hb' : 0 ≤ B) (hl₀ : l₀ ≤ 1/200)
    (hp : SlitPrepared M₀ G.vacuum (ξ T) A) (hx : ‖ξ T‖ = 1) :
    Reserve (target (ξ T) 𝓜) δ l₀ := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have ha := zero_le_one.trans hp.one
  let : Nontrivial H := ⟨ξ T,0,fun h => by simp [h] at hx⟩
  obtain ⟨C,hC,hh⟩ := vacuum_decay q hν ht hV
  let D := 2 * (4*C + 26000*(B*(100000*A)^3))
  have hd : 0 ≤ D := by unfold D; positivity
  have hM : 0 ≤ 1500*(B*A^3) := by positivity
  refine Reserve.of_eventual hM (fun {_ _ _ _ _} h hle => ⟨h.1.trans hle,h.2.mono hle⟩) ?_ ?_ hd
  · intro l s hs u hu
    refine ⟨hM,centered m hr hx ⟨hs.length.1,hs.length.2.trans hl₀⟩ ?_⟩
    exact fun f Y h => (hb f _ _ _ (zone_abs hu) hs.length Y h).charge hp hx
  have hi : Tendsto (fun s : ℝ => (s/2)^7) atTop atTop :=
    (tendsto_pow_atTop (by decide : (7:ℕ) ≠ 0)).comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
  filter_upwards [hh,eventually_ge_atTop 2,hi.eventually_ge_atTop (2*A)] with s hh' hs he
  intro l hl u hu
  have h₁ := zone_abs hu
  have h₂ : l ∈ Ioc (0:ℝ) (1/200) := ⟨hl.length.1,hl.length.2.trans hl₀⟩
  have hs' : 1 ≤ s/2 := by linarith only [hs]
  refine ⟨div_nonneg hd (by linarith only [hs]),centered m hr hx h₂ ?_⟩
  intro f Y h
  have h₃ := hb f _ _ _ h₁ hl.length Y h
  have h₄ := (display_scale (s := s) q hc hr h h₂ h₁ hh'.1).trans hh'.2
  have h₅ : 𝓜 ((axial f).disk l) ≤ M₀ := by
    refine q.planar.isotone fun z hz => mem_ball_zero_iff.mpr ?_
    have h₆ := near_chart f h₂.2 hz
    linarith only [h₆]
  refine (suppressed h₃ q.unit ((q.planar.isotone inter_subset_right).trans h₅)
    ((anti h₅).trans (le_join_right _ _)) hC h₄ hp hx hs' he).trans_eq ?_
  rw [show (s/2)⁻¹ = 2/s by rw [inv_div]]
  unfold D
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
end
