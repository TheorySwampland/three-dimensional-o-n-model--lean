module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Diameter
import Mathlib.Tactic.Positivity

/-! First hold the diameters fixed. At this stage one carrier for the
enlarged input works for every monomial of the exterior table. -/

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

open Planar.Stress.Fixed (IsBoundedObservable)
open Origin.Point.Trim (sample_continuous)

variable {ι : Type} [Fintype ι] {D : Planar.Stress.Multiple.Expansion.Window.Table ι}

def atScale (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table)
    (R : ℝ) (u : Slots) (ρ t e : ℝ) (D : Planar.Stress.Multiple.Expansion.Window.Table ι) : ℝ :=
  ∑ j, D.coeff j * localValue Λ Δ W R u ρ t e (D.term j)

theorem table_integral (hS : IsRawField F) {Y : Observable} (hy : IsBoundedObservable Y)
    (hD : D.compact) (a : Spacing) (z : Spacing → Spacing) :
    (∫ σ, Y σ * read F z a D σ ∂ν.toMeasure) =
      ∑ j, D.coeff j * ∫ σ, Y σ * Point.Trim.sample F z a (D.term j) σ ∂ν.toMeasure := by
  have hs (j) : IsBoundedObservable (Point.Trim.sample F z a (D.term j)) :=
    .of_continuous (sample_continuous hS a (hD j))
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => ((hy.mul (hs j)).integrable ν).const_mul _]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change Y σ * (∑ j, D.coeff j * Point.Trim.sample F z a (D.term j) σ) = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem localValue_eq (S : Scene hν s T W κ M δ m X U K Λ)
    {K' : ℝ} {L : Table →ₗ[ℝ] ℝ}
    (c : Carrier hν (enlarge m) (fun i => X i * m.read hν (probes Δ W R u ρ t e) i) U K' L)
    (hf : ∀ x ∈ tsupport (weight b), Free₀ (128*R) x)
    (hc : ∀ x ∈ tsupport (weight b), probes Δ W R u ρ t e * monic b.l x ∈ Clean (beyond R)) :
    localValue Λ Δ W R u ρ t e b = ∫ x, weight b x * L (monic b.l x) := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ tsupport (weight b)
  · have hv := hf x hx
    rw [compare_carrier S.carrier c (clean_monic _ hv.1 hv.2) (hc x hx),probes_monic,
      map_smul, smul_eq_mul, mul_assoc]
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul,zero_mul]

theorem atScale_limit (S : Scene hν s T W κ M δ m X U K Λ) (hU : (U : Filter ℕ) ≤ atTop)
    (hA : 0 ≤ A) (hX : Input m X A) (hρ : 8192 < ρ) (hr : Ready ρ t) (hu : Valid u)
    (hD : D.compact) (hd : Separate D)
    (hout : ∀ j k y, y ∈ tsupport ⇑((D.term j).f k) → ρ*R/2 < radius y) :
    ∀ᶠ e : ℝ in 𝓝[>] 0,
      Loaded m X (fun i => X i * m.read hν (probes Δ W R u ρ t e) i) u (budget M) ∧
      Tendsto (fun i => ∫ σ, (X i * m.read hν (probes Δ W R u ρ t e) i) σ *
        read F (axialUnit hν) (m.spacing i) D σ ∂ν.toMeasure) U
          (𝓝 (atScale Λ Δ W R u ρ t e D)) := by
  have hf (j) := separate_free hd hD j S.size hρ (hout j)
  filter_upwards [probes_loaded S.templates S.size hX hr hu,
    eventually_all.mpr fun j => probes_clean S hr hu (hD j) (hf j)] with e he hc
  let Y (i : ℕ) := X i * m.read hν (probes Δ W R u ρ t e) i
  obtain ⟨C,hC,hY⟩ := he.input S.size hA hX (budget_pos S.templates.size.2.2.1).le
  have hR' : 0 < 128*R := mul_pos (by norm_num) S.size
  obtain ⟨K',L,c⟩ := exists_carrier hν S.raw S.probe S.cluster hR' hC hY hU
  have ht (j : ι) :
      Tendsto (fun i => D.coeff j * ∫ σ, Y i σ *
        Point.Trim.sample F (axialUnit hν) (m.spacing i) (D.term j) σ ∂ν.toMeasure) U
          (𝓝 (D.coeff j * localValue Λ Δ W R u ρ t e (D.term j))) := by
    rw [localValue_eq S c (hf j) (hc j)]
    exact (block_limit S.raw S.probe S.measured S.cluster S.scales s S.dimension
      hR' hC hY hU c (hD j) (hf j)).const_mul _
  refine ⟨he,(tendsto_finsetSum Finset.univ fun j _ => ht j).congr' ?_⟩
  filter_upwards [hU hY.finite] with i hi
  exact (table_integral (ν := ν) S.raw hi hD (m.spacing i) (axialUnit hν)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end
