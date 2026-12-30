module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic.Shift
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Geometry
import Mathlib.Tactic.Linarith

/-! Thin smooth slabs converge strongly to a projected word of plane traces.
Their doubled moment includes repeated times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical Critical.Interaction MeasureTheory Filter NonGaussian
open Axis.Purity.Insert (Grid)
open Axis.Probe (Letter Traces placed)
open Axis.Margin (slabTest)
open Axis.Margin.PlaneWord (placed_compact placed_time_support placed_eventually_separate
  placed_inMeasure placed_square_bound placed_moment_limit)
open Radial.Magnetic (reads_project reading_memLp)
open Planar.Recovery.Plane (space project)
open Selection.Letter.Packet.Field.Annulus (move)
open scoped Topology

variable {m : ℕ}

/-- A separate smooth slab for each letter. -/
def slabWord (L : Fin m → Letter) (s : Fin m → ℝ) (n : ℕ) (i : Fin m) :=
  placed (slabTest n (L i).plane_smooth (L i).plane_compact) (s i)

theorem slab_admissible (L : Fin m → Letter) {s : Fin m → ℝ}
    (hs : ∀ i, 0 < s i) (hi : Function.Injective s) : ∀ᶠ n in atTop, Admissible (slabWord L s n) := by
  have hsep := placed_eventually_separate (fun i => (L i).plane_smooth) (fun i => (L i).plane_compact) hi
  have hpos (i) := placed_time_support (fun j => (L j).plane_smooth) (fun j => (L j).plane_compact) (hs i) s i
  filter_upwards [hsep, eventually_all.mpr hpos] with n hn hp
  refine ⟨placed_compact (fun i => (L i).plane_smooth) (fun i => (L i).plane_compact) n s, ?_, hn⟩
  intro i x hx
  linarith only [(abs_lt.mp (hp i x hx)).1]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)
    {M : MomentFamily 2} {hm : RepresentsMoments g.Q M} {T : Traces hm}

private theorem doubled_limit (T : Traces hm) (L : Fin m → Letter) (s : Fin m → ℝ) :
    Tendsto (fun n => ∫ w, (∏ i, w (componentTest (L i).color (slabWord L s n i)))^2 ∂g.Q.toMeasure)
      atTop (𝓝 (∫ w, (∏ i, T.read (L i).color (L i).level (L i).point.2
        (move (Pi.single 0 (s i)) w))^2 ∂g.Q.toMeasure)) := by
  let B := Fin.append L L
  have h := (placed_moment_limit hν g.raw g.vanishing g.limit g.probe g.cluster hm
    (fun i => (B i).color) (Fin.append s s)
    (fun i => (B i).plane_smooth) (fun i => (B i).plane_compact) (fun i => (B i).plane_nonneg)
    (fun i => T.limit (B i).color (B i).level (B i).point.2)
    (fun i => T.real (B i).color (B i).level (B i).point.2)).2
  simpa only [B, Fin.prod_univ_add (a := m) (b := m), Fin.append_left,
    Fin.append_right, slabWord, sq] using h

theorem trace_limit {L : Fin m → Letter} {s : Fin m → ℝ} {u : space g.Q} (hu : Radial.Magnetic.Reads T L s u) :
    ∃ X : ℕ → Lp ℂ 2 g.Q.toMeasure,
      (∀ n, ⇑(X n) =ᵐ[g.Q.toMeasure] evaluate (tests (fun i => (L i).color) (slabWord L s n))) ∧
      Tendsto (fun n => project g.Q (X n)) atTop (𝓝 u) := by
  let F (n : ℕ) (i : Fin m) (w : Field 2) : ℝ := w (componentTest (L i).color (slabWord L s n i))
  let H (i : Fin m) (w : Field 2) := T.read (L i).color (L i).level (L i).point.2 (move (Pi.single 0 (s i)) w)
  obtain ⟨_, hsq⟩ := placed_square_bound hν g.raw g.vanishing g.limit g.probe g.cluster hm
    (fun i => (L i).color) s (fun i => (L i).plane_smooth)
    (fun i => (L i).plane_compact) (fun i => (L i).plane_nonneg)
  have hF (n) : MemLp (fun w => (∏ i, F n i w : ℝ)) 2 g.Q.toMeasure :=
    (memLp_two_iff_integrable_sq (Finset.measurable_prod _ (fun _ _ =>
      (continuous_eval_const _).measurable)).aestronglyMeasurable).mpr (hsq n).1
  let X (n) := (Complex.ofRealCLM.comp_memLp' (hF n)).toLp _
  have hX (n) : ⇑(X n) =ᵐ[g.Q.toMeasure] fun w => ((∏ i, F n i w : ℝ) : ℂ) :=
    (Complex.ofRealCLM.comp_memLp' (hF n)).coeFn_toLp
  have hH := reading_memLp hν g.raw g.vanishing g.limit g.probe g.cluster T L s
  have ht := strong_product (f := F) (g := H)
    (fun _ _ => (continuous_eval_const _).aestronglyMeasurable)
    (fun i => placed_inMeasure hν g.raw g.vanishing g.limit hm (L i).color (s i)
      (T.limit (L i).color (L i).level (L i).point.2) (T.real (L i).color (L i).level (L i).point.2))
    hX hH.coeFn_toLp (doubled_limit g T L s)
  refine ⟨X, hX, ?_⟩
  rw [hu.unique (reads_project hH.coeFn_toLp)]
  exact ((project g.Q).continuous.tendsto _).comp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
end
