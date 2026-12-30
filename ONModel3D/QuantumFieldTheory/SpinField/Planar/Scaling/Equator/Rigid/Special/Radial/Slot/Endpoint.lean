module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slot.Start
import Mathlib.Tactic.Linarith

/-! At the terminal time the empty history pairs the original
input with the final test. No estimate is lost between planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace

namespace Experiment

variable {u : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Experiment u P H) {n : ℕ} {z : Config 2 n} {v : ℝ → H} {x : H}
    {B t a : ℝ} {Λ : Table →ₗ[ℝ] ℝ}

open Thermal.Exclusion.Delete.Exterior
open Thermal.Exclusion.Delete.Exterior.Shell (Slots Entry Valid)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready chart)
open Window (point centre extent budget probes)
open Packing (sites)

variable {ρ D L e : ℝ} {s : Slots}

open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Mixing (borel distance)

omit [CompleteSpace H] [CompleteSpace P.E] in
theorem family_one : E.family 1 = E.X := by
  funext i
  have he : E.mesh.read E.free 1 i = 1 := funext fun _ => map_one _
  rw [E.family_apply,he,mul_one]

omit [CompleteSpace H] [CompleteSpace P.E] in
theorem empty_clear (ht : 256*E.b < t) (z : Config 2 0) : E.Clear t z :=
  ⟨ht,⟨Function.injective_of_subsingleton _,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩

theorem empty (ht : 256*E.b < t) (μ : Fin 0 → Mark) (z : Config 2 0)
    {y : H} (hy : Reading E.C E.N E.j E.X t y) (x : H) :
    E.mixed t μ z x = (⟪y,x⟫_ℂ).re := by
  have hz := E.empty_clear ht z
  rw [← E.family_one] at hy
  refine tendsto_nhds_unique (E.limit hz μ x) (tendsto_const_nhds.congr fun e => ?_)
  simp only [array,Finset.univ_eq_empty,Finset.prod_empty]
  exact (E.test_apply hz.pos hy x).symm

theorem endpoint {k : ℕ} (hk : 2^32 < Mixing.factor k) (x : H) (z : P.E)
    (hz : Contour.wave E.J E.l E.p (Mixing.factor k*E.b) x 1 =
      E.p (Mixing.factor k*E.b-Mixing.factor k*E.b/4) (E.j z)) :
    Tendsto (fun i => ⟪borel (distance (E.r i) k) (E.X i), E.C.lift i z⟫_ℝ) u
      (𝓝 (Flow.cut (E.path (Mixing.factor k) x) [] 1)) := by
  have ht := E.far hk
  have hb := E.positive
  have hs : 256*E.b < Mixing.factor k*E.b/4 := by linarith
  have h : Mixing.factor k*E.b/4 ≤ Mixing.factor k*E.b := by linarith
  obtain ⟨y,hy,h₁⟩ := E.planes.reads E.positive E.ratio E.setup.positive E.setup.priced
    (show 32*E.b ≤ Mixing.factor k*E.b/4 by linarith)
  rw [Flow.cut_eq (s := []) (by trivial),path,score,
    show (E.b^3)^([]:Slots).length = 1 from pow_zero _,one_mul,
    E.empty hs _ _ hy,hz,E.heats.symmetric _ (sub_nonneg.mpr h)]
  exact inner_plane (h₁ _ h) (plate_limit E.ratio k) z

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
