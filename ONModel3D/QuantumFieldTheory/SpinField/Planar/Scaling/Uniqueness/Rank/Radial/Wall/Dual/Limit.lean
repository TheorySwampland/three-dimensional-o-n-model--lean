module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Moving.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Transfer.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Convergence

/-! The norm of the best prediction of a magnetic cylinder on a true
lattice box converges to the magnetic conditional norm on the same box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation (Point)
open NonGaussian (betaChi)
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Layer.Match.Sphere (Row)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ b r : ℝ}

open Planar.Recovery
open Planar.Recovery.Strong.Exterior (Cylinder)
open Thermal.Bond (probe Vector read)
open scoped BoundedContinuousFunction

variable {D U : Set (Point 2)} {Y : Thermal.Bond.Test}

open Planar.Recovery.Separation.Transfer (cost Square tendsto_cost)
open Planar.Recovery.Strong.Mesh (field)

private theorem cost_eq {Ω Ξ : Type*} {t : MeasurableSpace Ω} [m : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ρ : Measure Ξ} {g : Ξ → Ω}
    (hg : MeasurePreserving g ρ μ) (ht : t ≤ m)
    {F : Ω → ℝ} (hF : MemLp F 2 μ) {v : Lp ℝ 2 μ} (hv : (v : Ω → ℝ) =ᵐ[μ] F) :
    cost ρ ((μ[F | t]) ∘ g) ((μ[F | t]) ∘ g) (fun _ => 0) =
      ‖(condExpL2 ℝ ℝ ht v).val‖^2 := by
  have he : v = hF.toLp F := Lp.ext (hv.trans hF.coeFn_toLp.symm)
  have hh : Integrable (fun x => |0 - (μ[F | t]) x * (μ[F | t]) x|) μ :=
    ((integrable_const _).sub ((hF.condExp one_le_two).integrable_mul
      (hF.condExp one_le_two))).abs
  rw [cost,← real_inner_self_eq_norm_sq,L2.inner_def]
  let G := fun x => |0 - (μ[F | t]) x * (μ[F | t]) x|
  have hm : AEStronglyMeasurable G (ρ.map g) := by
    rw [hg.map_eq]
    exact hh.aestronglyMeasurable
  have hi := integral_map hg.measurable.aemeasurable hm
  rw [hg.map_eq] at hi
  refine hi.symm.trans ?_
  rw [he]
  apply integral_congr_ae
  filter_upwards [hF.condExpL2_ae_eq_condExp (𝕜 := ℝ) ht] with x hx
  unfold G
  rw [hx,zero_sub,abs_neg,abs_of_nonneg (mul_self_nonneg _),real_inner_self_eq_norm_sq,
    Real.norm_eq_abs,sq_abs,sq]

def boxPrediction (A : Set Site) (v : Vector ν) : Vector ν :=
  condExpL2 ℝ ℝ (Cell.information_le A) v

theorem box_limit {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (a i)) atTop (𝓝 Q))
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hD : Block.Unit.Rectangular D)
    (hY : Cylinder U Y) :
    Tendsto (fun i => ‖boxPrediction (location (a i) ⁻¹' D) (read ν hS f (a i) Y)‖)
      atTop (𝓝 ‖restrict D (probe Q Y)‖) := by
  let z := probeUnit ν S f
  obtain ⟨ρ,hρ,π,G,hπ,hπ',hG,hG',ht⟩ := Block.Coupling.exists_coupling hS hl
  let A := fun i => location (a i) ⁻¹' D
  let F := fun i => field S z (a i) ∘ π i
  let Z := fun i => Y ∘ field S z (a i)
  have hZ (i) : MemLp (Z i) 2 ν.toMeasure := hY.memLp_comp ν.toMeasure (lattice_scaled hS z (a i)).1
  have hF (i) : Measurable (F i) := (lattice_scaled hS z (a i)).1.comp (hπ i)
  have hv : Square ρ (fun i => (ν.toMeasure[Z i | Cell.information (A i)]) ∘ π i)
      ((Q.toMeasure[(Y : Field 2 → ℝ) | info D]) ∘ G) := by
    refine ⟨((hY.memLp _).condExp one_le_two).comp_measurePreserving ⟨hG,hG'⟩,
      fun i => ((hZ i).condExp one_le_two).comp_measurePreserving ⟨hπ i,hπ' i⟩,?_⟩
    exact Block.Unit.Moving.single hν hS ha hl hQ hπ hπ' hG hG' ht
      (hD.moving ha) (hY.memLp _) hZ (hY.converges hF hG ht)
  have hzero : Square ρ (fun _ _ => 0) (fun _ => 0) := by
    refine ⟨memLp_const _,fun _ => memLp_const _,?_⟩
    simp
  have hb := tendsto_cost hv hv hzero
  have hv' : (∀ i, cost ρ ((ν.toMeasure[Z i | Cell.information (A i)]) ∘ π i)
      ((ν.toMeasure[Z i | Cell.information (A i)]) ∘ π i) (fun _ => 0) =
      ‖boxPrediction (A i) (read ν hS f (a i) Y)‖^2) := fun i =>
    cost_eq ⟨hπ i,hπ' i⟩ (Cell.information_le _) (hZ i)
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν.toMeasure (Thermal.Bond.sample ν hS f (a i) Y))
  have hm : cost ρ ((Q.toMeasure[(Y : Field 2 → ℝ) | info D]) ∘ G)
      ((Q.toMeasure[(Y : Field 2 → ℝ) | info D]) ∘ G) (fun _ => 0) =
      ‖restrict D (probe Q Y)‖^2 :=
    cost_eq ⟨hG,hG'⟩ (info_le D) (hY.memLp _) (BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ Y)
  simp only [hv',hm] at hb
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hb.sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual
end
