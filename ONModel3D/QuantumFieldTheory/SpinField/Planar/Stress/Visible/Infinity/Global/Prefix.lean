module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Global
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Contract.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Action

/-! # A fixed magnetic prefix inside the annulus -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Sphere (Reading)
open Insertion.Radial (specialCoefficient)
open scoped Classical

variable {k m : ℕ} {r Δ : ℝ} {F : Reading} {T : Moving}

theorem act_eq_sum_leg (Δ : ℝ) (a : Fin 3) (H : Config 2 m → ℝ) (y : Config 2 m) :
    act Δ a H y = ∑ i, legAction Δ H y i a := by
  have hv : Insertion.Radial.special y a =
      ∑ i, Pi.single i (WardFlux.specialField (y i) a) := by
    funext j
    rw [Finset.sum_apply]
    exact (Fintype.sum_pi_single j (fun i => WardFlux.specialField (y i) a)).symm
  rw [act,hv,map_sum,specialCoefficient]
  simp only [legAction,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]

theorem differential_eq_sum_leg (Δ : ℝ) (b : Point 2) (H : Config 2 m → ℝ) (y : Config 2 m) :
    differential Δ b H y = ∑ i, ∑ a, b a * legAction Δ H y i a := by
  simp only [differential,act_eq_sum_leg,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The inner magnetic coordinates are fixed. Only the outer coordinates
enter the special conformal derivative. -/
theorem Law.prefix_flux (h : Law punctured Δ F T) (hR : Regular T) (hfar : Global.Vanishes T)
    (hf : ∀ {m : ℕ} (l : Fin m → Fin 2) (y : Config 2 m),
      Function.Injective (withCenter y) → AnalyticAt ℝ (F m l) y)
    (q : Fin k → Fin 2) (l : Fin m → Fin 2)
    {x : Config 2 k} {y : Config 2 m} (hx : Cluster (r/4) x) (hy : Beyond r y)
    (b : Point 2) (hr : 0 < r) :
    differential Δ b (fun z => F (k+m) (Fin.append q l) (Fin.append x z)) y =
      -(r^4 * ∫ u in unitShell, T (k+m) (strain (field b) u)
        (Fin.append q l) (r • u) (Fin.append x y)) := by
  have hx' (i) : radius (x i) < r := by linarith [hx.2 i]
  have hy' (i) : 2*r < radius (y i) := by linarith [hy.2 i]
  have hxy : Function.Injective (withCenter (Fin.append x y)) :=
    (show Cluster r x from ⟨hx.1,fun i => by linarith [hx' i]⟩).join hy
  have he (i : Fin (k+m)) :
      radius (Fin.append x y i) < r ∨ 2*r < radius (Fin.append x y i) := by
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact .inl (hx' i)
    | right i => rw [Fin.append_right]; exact .inr (hy' i)
  have ha := hf (Fin.append q l) (Fin.append x y) hxy
  rw [← h.global_flux hR hfar (Fin.append q l) hxy b hr he, differential_eq_sum_leg]
  conv_rhs => rw [Fin.sum_univ_add]
  have hlo (i : Fin k) : ¬ 2*r < radius (x i) := by linarith [hx' i]
  simp only [Fin.append_left,Fin.append_right,hlo,hy',ite_true,ite_false,
    Finset.sum_const_zero,zero_add]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [prefix_leg ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
