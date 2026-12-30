module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pack the stress slots around an input whose radius fluctuates
on the mesh. All the products fit in one fixed enlargement. -/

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

omit [CompleteSpace P.E] [CompleteSpace H]

def labels (s : Slots) (i : Fin s.length) : Mark := .inr (s.get i).2

theorem probes_array (s : Slots) (ρ t e : ℝ) :
    probes E.Δ E.W E.b s ρ t e =
      (E.b^3)^s.length • array E.Δ E.W (fun _ => e) (labels s) (centre E.b s ρ t) := by
  simp only [probes,array,labels,map_smul]
  simp only [MvPolynomial.smul_eq_C_mul,
    Finset.prod_mul_distrib,Fin.prod_const,map_pow]

theorem far (hρ : 2^32 < ρ) : 8192*E.b < ρ*E.b/4 := by
  have h := mul_lt_mul_of_pos_right hρ E.positive
  linarith only [h,E.positive]

theorem centre_clear (hρ : 2^32 < ρ) (hr : Ready ρ t) (hs : Valid s) :
    E.Clear (ρ*E.b/4) (centre E.b s ρ t) := by
  have hb := E.positive
  have hu (j) := Window.centre_norm hb hr hs j
  have hd := E.far hρ
  refine ⟨by linarith,⟨?_,fun j => ?_⟩,fun j => ?_⟩
  · intro i j h
    by_contra hij
    have ha := Window.centre_apart hb hr hs i j hij
    rw [h,dist_self] at ha
    linarith only [ha,Window.extent_pos (u := s) hb i,Window.extent_pos (u := s) hb j]
  · show 10*(2*E.b) < _
    linarith only [(hu j).1,hb]
  · linarith only [hd,(hu j).2,hb]

def outer : ℕ → ℕ :=
  (E.mesh.shift 0 (128*E.b) (mul_pos (by norm_num) E.positive).le).radius

theorem outer_scale :
    Tendsto (fun i => (E.mesh.spacing i).val * (E.outer i:ℝ)) atTop (𝓝 (128*E.b)) :=
  (E.mesh.shift 0 (128*E.b) (mul_pos (by norm_num) E.positive).le).scale

theorem outer_ratio :
    Tendsto (fun i => (E.outer i:ℝ)/E.N i) u (𝓝 (128*E.b)) :=
  E.setup.ratio E.outer_scale

def line (ρ t : ℝ) (s : Slots) (e : ℝ) : Table :=
  probes E.Δ E.W E.b s ρ t e

def Loaded (s : Slots) (Z : Table) : Prop :=
  ∀ᶠ i in u, ∃ w : Motion.Front (sites s).card (E.r i) (E.X i),
    w.inside (E.outer i) ∧ Motion.Prices (sites s) (budget E.M)
      (fun k : Fin (sites s).card => prediction (w.read k.succ) (w.radius k.succ)) ∧
    w.total = E.family Z i

private theorem loaded_order (s : Slots) (Z : Table) (n : ℕ) (o : Fin n ≃ ↥(sites s))
    (h : ∀ᶠ i in u, ∃ w : Motion.Front n (E.r i) (E.X i), w.inside (E.outer i) ∧
      (∀ k : Fin n, prediction (w.read k.succ) (w.radius k.succ) ≤
        budget E.M * Packing.weight (Packing.radius (sites s) (o k).val)) ∧
      w.total = E.family Z i) : E.Loaded s Z := by
  have he : n = (sites s).card := by simpa using Fintype.card_congr o
  subst n
  filter_upwards [h] with i hi
  obtain ⟨w,hw,hp,he⟩ := hi
  exact ⟨w,hw,⟨o,hp⟩,he⟩

theorem loaded (hr : Ready ρ t) (hs : Valid s) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, E.Loaded s (E.line ρ t s e) := by
  have hb := E.positive
  have hd : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ j : Fin s.length, 2*e < extent E.b s j := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos (Window.extent_pos hb j))] with e he
    linarith only [he.2]
  filter_upwards [hd,self_mem_nhdsWithin] with e he he₀
  let Z (j : Fin s.length) := (E.b^3) • seed E.Δ E.W e (.inr (s.get j).2)
  have ha : Apart (2*E.b) (centre E.b s ρ t) (extent E.b s) Z :=
    ⟨Window.extent_pos hb,fun j => Submodule.smul_mem _ _
      (scaled_ball E.templates (s.get j).2.1 (s.get j).2.2 he₀ (he j)),
      Window.centre_apart hb hr hs,fun j => by
        linarith only [(Window.centre_norm hb hr hs j).1,Window.extent_le hb j,hb]⟩
  refine E.loaded_order s _ _ (Window.order hs) ?_
  exact load E.free E.setup.large E.setup.size E.setup.radius E.setup.priced E.outer E.outer_scale
    (by linarith only [hb]) ha (Window.centre_inside hb hr hs)
    (fun j => (E.templates.price _ _ e he₀ _ (he j)).smul (E.b^3)) (Window.budget_bound hb E.M)

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
