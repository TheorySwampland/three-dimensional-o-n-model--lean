module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Legal

/-! Continuity and linearity of the averaged marked weight and one-edge transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Classical

open StatisticalMechanics MeasureTheory
open Construction.WallGate

variable {Ω S T : Finset Site} {M : Model Ω S T} {p : Node Ω → ℝ}

variable {J : Bond Ω → ℝ}

abbrev Requests (Ω : Finset Site) := List (Node Ω × Node Ω)

def source (M : Model Ω S T) (J : Bond Ω → ℝ) (x z : Node Ω) (l : Requests Ω)
    (p : Node Ω → ℝ) : ℝ :=
  avg S T p ((graph M).marked J x z l)

def step (M : Model Ω S T) (J : Bond Ω → ℝ) (x z : Node Ω) (l : Requests Ω)
    (p : Node Ω → ℝ) : ℝ :=
  avg S T p ((graph M).advance J x z l)

theorem avg_mono {F G : (Node Ω → ℝ) → ℝ}
    (hp : Legal S T p) (hF : Continuous F) (hG : Continuous G)
    (hle : ∀ u, 0 ≤ u → (∀ x, u x ≤ 1) → F u ≤ G u) :
    avg S T p F ≤ avg S T p G :=
  integral_mono
    ((hF.comp (continuous_input S T p)).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hG.comp (continuous_input S T p)).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun u => hle _ (fun x => (hp.input u x).1) (fun x => (hp.input u x).2))

theorem source_nonneg (M : Model Ω S T) (hJ : 0 ≤ J) (x z : Node Ω)
    (l : Requests Ω) (hp : Legal S T p) : 0 ≤ source M J x z l p :=
  integral_nonneg fun u => (graph M).marked_nonneg hJ (fun y => (hp.input u y).1) x z l

theorem source_double (M : Model Ω S T) (hJ : 0 ≤ J) (x z : Node Ω)
    (l : Requests Ω) (hp : Legal S T p) :
    source M J x z l p ≤
      (∏ e, Real.exp (J e)) * source M (fun e => 2 * J e) x z [] p := by
  have hh := avg_mono hp ((graph M).continuous_marked J x z l)
    (continuous_const.mul ((graph M).continuous_marked (fun e => 2 * J e) x z []))
    (fun _ hu hu' => (graph M).marked_double hJ hu hu' x z l)
  simp only [avg, Pi.mul_apply, integral_const_mul] at hh
  exact hh

theorem continuous_avg (S T : Finset Site) {F : (Node Ω → ℝ) → ℝ} (hF : Continuous F) :
    Continuous (fun p => avg S T p F) := by
  let v (p : Node Ω → ℝ) (u : Pattern 2 Ω) := F (fun x => p x * angle S T u x)
  have hv : Continuous v.uncurry := hF.comp (continuous_pi fun x =>
    ((continuous_apply x).comp continuous_fst).mul ((continuous_angle S T x).comp continuous_snd))
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous (μ := reference 2 Ω) hv isCompact_univ

theorem continuous_step (M : Model Ω S T) (J : Bond Ω → ℝ)
    (x z : Node Ω) (l : Requests Ω) : Continuous (step M J x z l) :=
  continuous_avg S T ((graph M).continuous_advance J x z l)

theorem step_eq (M : Model Ω S T) (J : Bond Ω → ℝ) (x z : Node Ω) (l : Requests Ω)
    (p : Node Ω → ℝ) :
    step M J x z l p =
      ∑ e, (graph M).incident J x e * source M J ((graph M).other x e) z l p := by
  have hi (e : Bond Ω) : Integrable (fun u : Pattern 2 Ω => (graph M).incident J x e *
      (graph M).marked J ((graph M).other x e) z l
        (fun v => p v * angle S T u v)) (reference 2 Ω) :=
    (((graph M).continuous_marked J ((graph M).other x e) z l).comp
      (continuous_input S T p)).integrable_of_hasCompactSupport (.of_compactSpace _)
      |>.const_mul _
  unfold step avg Network.advance
  rw [integral_finsetSum Finset.univ (fun e _ => hi e)]
  exact Finset.sum_congr rfl fun e _ => integral_const_mul _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
