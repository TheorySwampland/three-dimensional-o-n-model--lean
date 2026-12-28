module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Bridge

/-! # Transport and radial vectors along moving lattice tuples -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open Insertion.Radial
open scoped Topology InnerProductSpace Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ A C ε δ ρ t : ℝ}
    {F G : Point 2 → Point 2} {φ ψ : Point 2 → ℝ}
    {n : ℕ → ℕ} {m k r d : ℕ}

variable {f g : ℕ → Site → Site} {w v : ℕ → Site → ℝ}
    {τ : ℕ → ℕ}

def Tracks (n : ℕ → ℕ) (f : ℕ → Site → Site) (w : ℕ → Site → ℝ)
    (F : Point 2 → Point 2) (φ : Point 2 → ℝ) : Prop :=
  ∀ (τ : ℕ → ℕ), Tendsto τ atTop atTop →
    ∀ (x : ∀ j : ℕ, ↥(shell (n (τ j)))) (y : Point 2), y ∈ Transport.region →
    Tendsto (fun j => position (mesh (n (τ j))) (x j).val) atTop (𝓝 y) →
    Tendsto (fun j => position (mesh (n (τ j))) (f (τ j) (x j).val)) atTop (𝓝 (F y)) ∧
      Tendsto (fun j => w (τ j) (x j).val) atTop (𝓝 (φ y))

theorem tracks_placed (hn : Tendsto n atTop atTop) (hp : Transport.Placement K F φ)
    (A Δ : ℝ) :
    Tracks n (fun j => Transport.placed F A (n j))
      (fun j => Transport.multiplier φ Δ A (n j))
      (fun y => A • F y) (fun y => A^Δ * φ y) := by
  intro τ ht x y hy hx
  have hr : ∀ᶠ j in atTop, 0 < n (τ j) :=
    (hn.comp ht).eventually (eventually_gt_atTop 0)
  have hh : Tendsto (fun j => position (mesh (n (τ j))) (x j).val)
      atTop (𝓝[Transport.region] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx, hr.mono fun j hj =>
      Transport.shell_region hj (x j).property⟩
  refine ⟨?_, ((hp.weight y hy).tendsto.comp hh).const_mul _⟩
  refine (((hp.continuous y hy).tendsto.comp hh).const_smul A).congr_dist ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
    (mesh_vanishing.comp (hn.comp ht))
  rw [dist_comm]
  exact Transport.placed_dist _ _ _ _

theorem point_limit (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hp : Model K F φ) (l : Fin m → Fin 2)
    {x : ℕ → Config 2 m} {y : Config 2 m} (hy : Domain y)
    (hx : Tendsto x atTop (𝓝 y)) (hr : ∀ᶠ j in atTop, ∀ i, x j i ∈ Transport.region) :
    Tendsto (fun j => point K Δ F φ l (x j)) atTop (𝓝 (point K Δ F φ l y)) := by
  have hh (i : Fin m) : Tendsto (fun j => x j i) atTop (𝓝[Transport.region] y i) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mp hx i, hr.mono fun _ h => h i⟩
  have hf : Tendsto (fun j => F ∘ x j) atTop (𝓝 (F ∘ y)) :=
    tendsto_pi_nhds.mpr fun i => (hp.1.continuous _ (hy.2 i)).tendsto.comp (hh i)
  have hw := tendsto_finsetProd Finset.univ fun i _ =>
    (hp.1.weight _ (hy.2 i)).tendsto.comp (hh i)
  exact hw.smul ((state_smooth hc l (hp.good hy)).continuousAt.tendsto.comp hf)

theorem column_pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (f g : Site → Site) (w v : Site → ℝ) (l : Fin m → Fin 2) (q : Fin k → Fin 2)
    (x : Fin m → ↥(shell r)) (y : Fin k → ↥(shell r)) :
    (∫ σ, column z f w l x σ * column z g v q y σ ∂ν.toMeasure) =
      (∏ i, w (x i).val) * (∏ i, v (y i).val) *
        ((z (mesh r)).val ^ (m+k) * spinMoment ν (Fin.append l q)
          (Fin.append (fun i => f (x i).val) (fun i => g (y i).val))) := by
  have he (σ : SpinConfiguration 2) :
      (∏ i, (σ (Fin.append (fun i => f (x i).val) (fun i => g (y i).val) i)).val
        (Fin.append l q i)) =
        (∏ i, (σ (f (x i).val)).val (l i)) * ∏ i, (σ (g (y i).val)).val (q i) := by
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
      (Finset.prod_congr rfl fun i _ => ?_)
    · erw [Fin.append_left]
    · erw [Fin.append_right]
  unfold column spinMoment
  simp_rw [he]
  rw [pow_add]
  simp only [mul_mul_mul_comm ((z (mesh r)).val^m * _), integral_const_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode
end
