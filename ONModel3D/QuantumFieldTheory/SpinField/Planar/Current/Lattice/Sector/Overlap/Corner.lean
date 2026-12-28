module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Uniform

/-!
# Two spins on the four choices of sides

Both ordered products of two spins in folded coordinates are combinations of
four words. All letters and all mirror pairs stay at a common distance, so
the second-order bounds of the four words add up.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation Filter
open Critical.Interaction hiding radius
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_vanishing)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold (leg M Positive)
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Scaling.Collision (cell)
open QFTInfra.Field.CorrelationFunction
open Lattice.Bound (Base)
open Functional (Word mirror flip spinAt bondAt Magnetic Separated Front firstFold secondFold)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M' : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K' : Kernel 2} {Δ : ℝ} {m a b : ℕ} {η : ℝ}
    {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- The two spins at the four choices of sides. -/
def corner {X : Type*} (f : X → X) (x y : X) (e : Fin 2 × Fin 2) : Fin 2 → X :=
  ![if e.1 = 0 then x else f x, if e.2 = 0 then y else f y]

theorem corner_word (u v : Point 2) (e : Fin 2 × Fin 2) :
    Functional.word ![.inl 0, .inl 1] (corner mirror u v e) =
      spinAt 0 (if e.1 = 0 then u else mirror u) + spinAt 1 (if e.2 = 0 then v else mirror v) := by
  unfold Functional.word
  rw [Fin.univ_val_map]
  rfl

theorem cell_tendsto (hr : Tendsto r atTop atTop) (u : Point 2) :
    Tendsto (fun j => position (mesh (r j)) (cell (mesh (r j)) u)) atTop (𝓝 u) := by
  have ht := Bound.tendsto_cell (n := 1) (b := fun j => mesh (r j)) (mesh_vanishing.comp hr)
    (y := fun _ _ => u) (q := fun _ => u) tendsto_const_nhds
  exact (tendsto_pi_nhds.mp ht) 0

theorem corner_tendsto (hr : Tendsto r atTop atTop) (u v : Point 2) (e : Fin 2 × Fin 2) :
    Tendsto (fun j => position (mesh (r j)) ∘
      corner M (cell (mesh (r j)) u) (cell (mesh (r j)) v) e) atTop (𝓝 (corner mirror u v e)) := by
  have hm (p : Point 2) : Tendsto (fun j => position (mesh (r j)) (M (cell (mesh (r j)) p)))
      atTop (𝓝 (mirror p)) := by
    simp only [position_mirror]
    exact (mirror_continuous.tendsto p).comp (cell_tendsto hr p)
  refine tendsto_pi_nhds.mpr fun k => ?_
  obtain ⟨e₁, e₂⟩ := e
  fin_cases k <;> fin_cases e₁ <;> fin_cases e₂ <;>
    first
      | exact cell_tendsto hr _
      | exact hm _

/-- Spins in front of the mirror and all mirror images are distinct. -/
theorem corner_injective {u v : Point 2} {p : Config 2 m} (hu : 0 < u 0) (hv : 0 < v 0)
    (hp : ∀ k, 0 < p k 0) (huv : u ≠ v) (hpi : Function.Injective p) (hup : ∀ k, u ≠ p k)
    (hvp : ∀ k, v ≠ p k) (e : Fin 2 × Fin 2) :
    Function.Injective (Fin.append (corner mirror u v e)
      (Fin.append p fun k => mirror (p k))) := by
  have hf {x y : Point 2} (hx : 0 < x 0) (hy : 0 < y 0) : x ≠ mirror y :=
    Functional.front_ne_mirror hx hy
  have hmi := Functional.mirror_injective
  have hside {x : Point 2} (hx : 0 < x 0) (hxp : ∀ k, x ≠ p k) (t : Fin 2) (k : Fin m) :
      (if t = 0 then x else mirror x) ≠ p k ∧ (if t = 0 then x else mirror x) ≠ mirror (p k) := by
    split
    · exact ⟨hxp k, hf hx (hp k)⟩
    · exact ⟨(hf (hp k) hx).symm, hmi.ne (hxp k)⟩
  refine Fin.append_injective_iff.mpr ⟨?_, Fin.append_injective_iff.mpr
    ⟨hpi, hmi.comp hpi, fun k k' => hf (hp k) (hp k')⟩, ?_⟩
  · have hne : corner mirror u v e 0 ≠ corner mirror u v e 1 := by
      change (if e.1 = 0 then u else mirror u) ≠ (if e.2 = 0 then v else mirror v)
      split <;> split
      · exact huv
      · exact hf hu hv
      · exact (hf hv hu).symm
      · exact hmi.ne huv
    intro k k' hk
    fin_cases k <;> fin_cases k'
    · rfl
    · exact absurd hk hne
    · exact absurd hk.symm hne
    · rfl
  · intro k k'
    refine Fin.addCases (fun k' => ?_) (fun k' => ?_) k'
    · rw [Fin.append_left]
      fin_cases k
      · exact (hside hu hup e.1 k').1
      · exact (hside hv hvp e.2 k').1
    · rw [Fin.append_right]
      fin_cases k
      · exact (hside hu hup e.1 k').2
      · exact (hside hv hvp e.2 k').2

/-- The second-order bound for all corners together. -/
theorem corner_second (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ M' W K' Δ) (ht : BoundedTwist)
    (hr : Tendsto r atTop atTop) (c : Fin 2 × Fin 2 → ℝ) (i : Fin m → Fin 2) {p : Config 2 m}
    {u v : Point 2} (hi : ∀ e, Function.Injective (Fin.append (corner mirror u v e)
      (Fin.append p fun k => mirror (p k)))) :
    SecondOrder z r (heads z r c ![.inl 0, .inl 1] fun e j =>
      corner M (cell (mesh (r j)) u) (cell (mesh (r j)) v) e) i p := by
  obtain ⟨δ, hδ, hd⟩ := exists_gap hi
  refine ⟨δ / 8, by positivity, fun κ ε K _ hK hε => ?_⟩
  let R := ∑ e, ‖corner mirror u v e‖
  have hR (e) : ‖corner mirror u v e‖ ≤ R :=
    Finset.single_le_sum (f := fun e => ‖corner mirror u v e‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ e)
  obtain ⟨N, hN⟩ := exists_nat_ge (R + ‖p‖ + δ + 2)
  have hR₀ : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb (e : Fin 2 × Fin 2) := spin_prediction (κ := κ) hν hS hl ht hr i hδ
    (y := corner mirror u v e) (by
      have hh := hd e (Fin.castAdd _ 0) (Fin.castAdd _ 1)
        (fun hk => absurd (Fin.castAdd_injective 2 (m + m) hk) (by decide))
      simpa only [Fin.append_left] using hh)
    (fun k k' => by
      have hh := hd e (Fin.castAdd _ k) (Fin.natAdd 2 (Fin.castAdd m k'))
        (fun hk => by have := congrArg Fin.val hk; simp at this; omega)
      simpa only [Fin.append_left, Fin.append_right] using hh)
    (fun k k' => by
      have hh := hd e (Fin.castAdd _ k) (Fin.natAdd 2 (Fin.natAdd m k'))
        (fun hk => by have := congrArg Fin.val hk; simp at this; omega)
      simpa only [Fin.append_left, Fin.append_right] using hh)
    (corner_tendsto hr u v e) hK hε (N := N) (by linarith [hR e])
  choose B hB using hb
  refine ⟨N, ∑ e, |c e| * B e, ?_, ?_⟩
  · have : (2 : ℝ) ≤ N := by linarith [norm_nonneg p]
    exact_mod_cast this
  filter_upwards [eventually_all.mpr hB] with j hj C hC
  have he : heads z r c ![.inl 0, .inl 1] (fun e j => corner M (cell (mesh (r j)) u)
      (cell (mesh (r j)) v) e) j * smears z (r j) ⌊κ * r j⌋₊ C i ^ 2 =
      ∑ e, c e • (head z (r j) ![.inl 0, .inl 1] (corner M (cell (mesh (r j)) u)
        (cell (mesh (r j)) v) e) * smears z (r j) ⌊κ * r j⌋₊ C i ^ 2) := by
    unfold heads
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => smul_mul_assoc _ _ _
  have hQ : IsBoundedObservable (smears z (r j) ⌊κ * r j⌋₊ C i ^ 2) :=
    .of_continuous ((smears_continuous z (r j) ⌊κ * r j⌋₊ C i).pow 2)
  rw [he]
  constructor
  · intro σ τ hs
    rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun e _ => congrArg (c e * ·) ((hj e C hC).1 hs)
  · refine (prediction_finsetSum_le _ _ (fun e => ((head_bounded z (r j) _ _).mul hQ).smul (c e))
      Finset.univ).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [prediction_smul]
    exact mul_le_mul_of_nonneg_left (hj e C hC).2 (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap
end
