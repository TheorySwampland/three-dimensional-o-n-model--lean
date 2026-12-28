module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Fold.Merge

/-!
# Bound at the endpoint of the detour

The translated positive face is now strictly below the negative face.
Their joint reflected square contains no test, so it costs a fixed
exponential in the number of face patches. The other square is the
inner test with all the remaining factors doubled.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Fold

open Critical Filter NonGaussian MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram WallGate Move
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : Observable}
  {K T : Type} {L J n m k d : ℕ} {i : Fin 3} {v : Site}

def movedEnd (P : Family (Panel K i.val)) (v : Site) : Family K :=
  ⟨Move.moved (faceEnd P true).bonds v, fun b => ((faceEnd P true).sites b).image (v + ·)⟩

def outside (P : Family (Panel K i.val)) (v : Site) : Family (K ⊕ K) :=
  (movedEnd P v).join (faceEnd P false)

variable {P : Family (Panel K i.val)}

theorem Shape.moved_low (h : Shape P L n k m)
    (hv : v i ≤ -(((2*L+8)*n : ℕ) : ℤ)) (b : K)
    {x : Site} (hx : x ∈ (movedEnd P v).sites b) :
    x i ≤ -((L*n : ℕ) : ℤ) - 8*n := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  have hy' := ((Pressure.box_mem_iff _ _).mp ((good_end h.good true).inside b hy) i).2
  rw [Pi.add_apply]
  rw [Nat.add_mul, Nat.mul_assoc] at hv
  omega

theorem Shape.outside_good (h : Shape P L n k m) (a : Scale n k m)
    (hb : v ∈ box (travel L*n)) (hv : v i ≤ -(((2*L+8)*n : ℕ) : ℤ)) :
    (outside P v).Good (L + travel L) n m := by
  have h₁ : (movedEnd P v).Good (L + travel L) n m := (good_end h.good true).shift hb
  have h₂ := good_end h.good false
  refine Family.Good.join h₁ (Family.Good.grow h₂ (Nat.le_add_right _ _)) ?_
  intro b x hx c y hy
  have hl := h.moved_low hv b hx
  have hr := ((Pressure.box_mem_iff _ _).mp (h₂.inside c hy) i).1
  have := a.narrow
  exact far (i := i) (by omega)

theorem Shape.outside_low (h : Shape P L n k m) (a : Scale n k m)
    (hv : v i ≤ -(((2*L+8)*n : ℕ) : ℤ)) :
    ∀ b, ∀ x ∈ (outside P v).sites b, (Normal.axis i).ht x ≤ plane k m - m := by
  rintro (b | b) x hx
  · have hl := h.moved_low hv b hx
    have := a.outer
    rw [Normal.axis_ht, plane]
    omega
  · have hl := h.low b x hx
    rw [Normal.axis_ht, plane]
    omega

variable [Fintype K]

theorem moment_end (P : Family (Panel K i.val))
    (hν : IsFreeBoundaryState betaChi ν) (f : Observable) (v : Site) :
    moment ν ((faceEnd P true).value ν) (f * (fixedGroup P).value ν) v =
      ∫ σ, (outside P v).value ν σ * (f * (tailGroup P).value ν) σ ∂ν.toMeasure := by
  have he (σ : SpinConfiguration 2) :
      (movedEnd P v).value ν σ = QFTInfra.LatticeMaximalCorrelation.shift v
        ((faceEnd P true).value ν) σ := word_move hν _ _ _
  unfold moment
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [Pi.mul_apply, outside, fixedGroup, Family.value_join, he]
  ring

theorem terminal (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (K : Type) [Fintype K] (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k m, Scale n k m → ∀ (i : Fin 3) (P : Family (Panel K i.val)),
      Shape P L n k m → ∀ f, Test n f →
      ∀ v ∈ box (travel L*n), v i ≤ -(((2*L+8)*n : ℕ) : ℤ) →
        moment ν ((faceEnd P true).value ν) (f * (fixedGroup P).value ν) v ^ 2 ≤
          Real.exp (C * ((n : ℝ) / m)^2) * (merge P (plane k m)).mean ν f := by
  obtain ⟨C, hC, hc⟩ := reflect_bound hν ht (K ⊕ K) (L + travel L) 2 8
  refine ⟨C, hC, ?_⟩
  intro n k m a i P h f hf v hb hv
  have h₁ := h.outside_good a hb hv
  have h₂ := good_tail h.good
  have hl := h.outside_low a hv
  have hr := h.tail_high
  have hm : m ≤ n := by have := a.narrow; omega
  have hu := hc n m a.wide hm _ _ h₁ _ (cubic_axis i) _ a.plane_le (.inr hl)
  rw [moment_end P hν, mean_merge]
  exact Family.cauchy hν hf h₁ h₂ (plane k m)
    (fun b x hx => (hl b x hx).trans (sub_le_self _ (by omega)))
    (fun b x hx => le_trans (le_add_of_nonneg_right (by omega)) (hr b x hx))
    (a.box_plane i) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Fold
end
