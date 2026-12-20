module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarAmplitude

/-! Average a planar observable over the independent sign changes
at every site, then push the squared amplitudes to the product prior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open scoped unitInterval

variable {V : Type}

def planarCoords (η : V → Spin 2) : (V → ℝ) × (V → ℝ) :=
  (fun i => (η i).val 0,fun i => (η i).val 1)

theorem continuous_planarCoords : Continuous (planarCoords (V := V)) := by
  have hc (i : V) (k : Fin (2:ℕ+)) : Continuous (fun η : V → Spin 2 => (η i).val k) :=
    (EuclideanSpace.proj k).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))
  exact (continuous_pi fun i => hc i 0).prodMk (continuous_pi fun i => hc i 1)

def signedPair (u : V → I) (b c : V → Bool) : (V → ℝ) × (V → ℝ) :=
  (signedCoordinate u b,signedCoordinate (otherBlock u) c)

theorem continuous_signedPair (b c : V → Bool) : Continuous fun u => signedPair u b c :=
  (continuous_pi fun i => (continuous_radius i).mul_const _).prodMk
    (continuous_pi fun i => ((continuous_radius i).comp continuous_otherBlock).mul_const _)

variable [Fintype V] [DecidableEq V]

theorem sign_orbit_sum (H : ((V → ℝ) × (V → ℝ)) → ℝ) (η : V → Spin 2) :
    (∑ b, ∑ c, H (signedPair (squaredField η) b c)) =
      ∑ b, ∑ c, H (planarCoords (signAction b c η)) := by
  let e (k : Fin (2:ℕ+)) : Equiv.Perm (V → Bool) :=
    Equiv.piCongrRight fun i => adjustSign ((η i).val k)
  refine Fintype.sum_equiv (e 0) _ _ fun b => Fintype.sum_equiv (e 1) _ _ fun c =>
    congrArg H (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · change radius (squaredField η) i * _ =
      (rotateSpin (planarSigns (e 0 b i) (e 1 c i)) (η i)).val 0
    rw [radius_squaredField,planarSigns_first,adjustSign_apply]
    rfl
  · change radius (otherBlock (squaredField η)) i * _ =
      (rotateSpin (planarSigns (e 0 b i) (e 1 c i)) (η i)).val 1
    rw [radius_otherField,planarSigns_second,adjustSign_apply]
    rfl

def signCount (V : Type) [Fintype V] [DecidableEq V] : ℝ :=
  (Fintype.card (V → Bool):ℝ)^2

theorem signCount_pos (V : Type) [Fintype V] [DecidableEq V] : 0 < signCount V := by
  unfold signCount
  positivity

theorem integral_planar_average {H : ((V → ℝ) × (V → ℝ)) → ℝ} (hH : Continuous H) :
    signCount V * (∫ η, H (planarCoords η) ∂spinProduct 2 V) =
      ∫ u, ∑ b, ∑ c, H (signedPair u b c) ∂Measure.pi fun _ => amplitudePrior := by
  have hc : Continuous fun u => ∑ b, ∑ c, H (signedPair u b c) :=
    continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun c _ =>
      hH.comp (continuous_signedPair b c)
  have hm := squaredField_preserving V
  rw [← hm.map_eq,integral_map hm.aemeasurable hc.aestronglyMeasurable]
  simp only [sign_orbit_sum]
  have hi (b c : V → Bool) : Integrable (fun η => H (planarCoords (signAction b c η)))
      (spinProduct 2 V) :=
    ((hH.comp continuous_planarCoords).comp (signAction b c).continuous
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun c _ => hi b c)]
  have he (b c : V → Bool) :
      (∫ η, H (planarCoords (signAction b c η)) ∂spinProduct 2 V) =
        ∫ η, H (planarCoords η) ∂spinProduct 2 V :=
    (signAction_preserving b c).integral_comp (signAction b c).measurableEmbedding
      (fun η => H (planarCoords η))
  simp only [integral_finsetSum _ (fun c _ => hi _ c),he,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,signCount,sq,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison
end
