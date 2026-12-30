module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Array
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The diameter of a stress template can be sent to zero after smearing
the exterior marks. Only a compact set of separate configurations enters
the integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (Measured axialUnit)
open Planar.Stress.Fixed (Observable)
open Planar.Stress (position)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ R A K : ℝ} {m : Mesh ν F p Q R} {X : ℕ → Observable}
    {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ} {n : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Thermal.Exclusion.Delete.Exterior hiding position
open Thermal.Exclusion.Delete.Exterior.Shell (Slots Valid)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready)
open Planar.Stress.Multiple.Expansion.Window (Block)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Equator.Rigid (normalizedKernel)

variable {u : Slots} {B M κ δ ρ t e : ℝ} {b : Block}
    {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table}


def localValue (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table)
    (R : ℝ) (u : Slots) (ρ t e : ℝ) (b : Block) : ℝ :=
  ∫ x, weight b x * (R^3)^u.length *
    Λ (array Δ W (fun _ => e) (marks u b) (config R u ρ t x))

def meanValue (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table)
    (R : ℝ) (u : Slots) (ρ t : ℝ) (b : Block) : ℝ :=
  ∫ x, weight b x * (R^3)^u.length *
    mean Λ Δ W (marks u b) (config R u ρ t x)

theorem localValue_limit (S : Scene hν s T W κ M δ m X U K Λ) (hr : Ready ρ t) (hu : Valid u)
    (hb : b.compact) (hf : ∀ x ∈ tsupport (weight b), Free₀ (128*R) x) :
    Tendsto (fun e => localValue Λ Δ W R u ρ t e b) (𝓝[>] 0)
      (𝓝 (meanValue Λ Δ W R u ρ t b)) := by
  let D := tsupport (weight b)
  let v : Config 2 b.n → Config 2 (u.length+b.n) := config R u ρ t
  let L := v '' D
  let f (x : Config 2 b.n) := weight b x * (R^3)^u.length
  let g (x : Config 2 b.n) := mean Λ Δ W (marks u b) (v x)
  let g₀ (e : ℝ) (x : Config 2 b.n) := Λ (array Δ W (fun _ => e) (marks u b) (v x))
  have hv : Continuous v := config_continuous _ _ _ _
  have hD : IsCompact D := weight_compact hb
  have hL : IsCompact L := hD.image hv
  have hx (x) (h : x ∈ D) := config_free S.size hr hu (hf x h)
  have hfree : ∀ z ∈ L, Free₀ R z := by
    rintro _ ⟨x,h,rfl⟩
    exact hx x h
  have he (φ : Config 2 b.n → ℝ) : (∫ x, f x * φ x) = ∫ x in D, f x * φ x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx' => ?_).symm
    change weight b x * _ * _ = 0
    rw [image_eq_zero_of_notMem_tsupport hx',zero_mul,zero_mul]
  have hc : ContinuousOn f D := ((weight_continuous b).mul continuous_const).continuousOn
  have hg : ContinuousOn g D := fun x h =>
    (S.continuousAt (marks u b) (hx x h)).comp_continuousWithinAt (hv.continuousWithinAt)
  have hlim : Tendsto (fun e => ∫ x in D, f x * g₀ e x) (𝓝[>] 0) (𝓝 (∫ x in D, f x * g x)) := by
    have hi : IntegrableOn (fun x => ‖f x‖ * (1 + ‖g x‖)) D :=
      (hc.norm.mul (continuousOn_const.add hg.norm)).integrableOn_compact hD
    have hd := fine_diagonal (n := u.length + b.n)
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
    · filter_upwards [hd.eventually (S.array_continuous (marks u b) hL hfree)] with e hg'
      exact ((hc.mul (hg'.comp hv.continuousOn (Set.mapsTo_image v D))).integrableOn_compact
        (μ := volume) hD).1
    · filter_upwards [hd.eventually (S.uniform (marks u b) hL hfree one_pos)] with e he'
      refine (ae_restrict_mem hD.measurableSet).mono fun x hx' => ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ _).trans (add_le_add ?_ le_rfl)) (norm_nonneg _)
      rw [Real.norm_eq_abs]
      exact he' _ ⟨x,hx',rfl⟩
    · refine (ae_restrict_mem hD.measurableSet).mono fun x hx' => ?_
      exact ((S.limit (marks u b) (hx x hx')).comp hd).const_mul (f x)
  change Tendsto (fun e => ∫ x, f x * g₀ e x) _ (𝓝 (∫ x, f x * g x))
  rw [he g]
  exact hlim.congr fun e => (he (g₀ e)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end
