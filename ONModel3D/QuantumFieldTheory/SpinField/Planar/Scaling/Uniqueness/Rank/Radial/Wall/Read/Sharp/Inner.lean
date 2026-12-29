module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp.Rounded

/-! The moving inner observation is divided by the heat norm at the
reference radius. Its outer prediction recovers the actual ratio of the
two lattice norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp

open Critical Critical.Interaction MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Thermal.Bond (Magnetic Vector Observable D D_pos D_antitone width direction)
open Thermal.Bond.Single
open Thermal.Bond.Single.Barrier.Compact (StrongOn Weak Retained Approximation)
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Strong.Exterior (Cylinder)
open scoped Topology InnerProductSpace BoundedContinuousFunction

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u m : ℕ → ℕ} {Δ ρ K d : ℝ}
    {p : Ultrafilter ℕ} {s t : Spacing} {n : ℕ} {X : ℕ → Observable}
    {v w : Magnetic Q} {hS : IsRawField S} {hu : ∀ i, 0 < u i}

open Barrier.Compact (predicted_smul vector_smul shell_direction)
open Thermal.Bond (norm_direction)

def signal (ν : Thermal.Bond.State) (t : Spacing) (n : ℕ) : Observable :=
  ratio ν t n • Barrier.Compact.shell ν (index t n)

theorem prediction (hν : IsFreeBoundaryState betaChi ν) (t : Spacing) (n : ℕ) :
    ‖predicted ν (width 1 (index t n)) (signal ν t n)‖ = ratio ν t n := by
  rw [signal,predicted_smul,shell_direction,norm_smul,norm_direction hν,
    Real.norm_eq_abs,abs_of_pos (ratio_pos hν t n),mul_one]

theorem signal_eq (hν : IsFreeBoundaryState betaChi ν) (t : Spacing) (n : ℕ) :
    vector ν (signal ν t n) =
      (D ν (width 1 n))⁻¹ • predicted ν ((index t n:ℝ)/16) (Thermal.Unit.U ν 0) := by
  let m := index t n
  let G : Observable := ⟨_,continuous_resample betaChi (Thermal.Bond.ball ((m:ℝ)/16))
    (Thermal.Unit.U ν 0)⟩
  have he : Barrier.Compact.shell ν m = (D ν (width 1 m))⁻¹ • G := by
    exact ContinuousMap.ext fun _ => div_eq_inv_mul _ _
  rw [signal,he,smul_smul,ratio,div_eq_inv_mul,mul_assoc,
    mul_inv_cancel₀ (D_pos hν _).ne',mul_one,vector_smul]
  rfl

def half (t : Spacing) : Spacing := ⟨t.val/2,half_pos t.property⟩

theorem sample_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (f : RealTest) {F : Thermal.Bond.Test} (hn : 0 < n)
    (hF : Outside ((half t).val/4) F) :
    ⟪vector ν (signal ν t n),Thermal.Bond.read ν hS f (reciprocal n hn) F⟫_ℝ =
      ⟪original ν n,Thermal.Bond.read ν hS f (reciprocal n hn) F⟫_ℝ := by
  let a := (index t n:ℝ) / (4*n)
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he : width a n = (index t n:ℝ)/16 := by
    unfold width a
    field_simp
    ring
  have hst : a ≤ (half t).val := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    change (index t n:ℝ) ≤ t.val/2 * (4*n)
    have h₁ := radius_le t n
    unfold width at h₁
    nlinarith only [h₁,show 0 < t.val from t.property,hp]
  have ho := Outer.outside (div_le_div_of_nonneg_right hst (by norm_num : (0:ℝ) ≤ 4)) hF
  rw [signal_eq hν,← he,original,real_inner_smul_left,real_inner_smul_left,
    Barrier.orthogonal hν hS f hn ho]

theorem approximate (hν : IsFreeBoundaryState betaChi ν)
    (hρ : 0 < ρ) (hr : ρ < 3) (hK : 0 < K) (ht : t.val ≤ 1)
    (hu : Tendsto u (p : Filter ℕ) atTop) (hm : ∀ᶠ i in p, Retained ν ρ K (u i)) :
    Approximation ν (fun i => index t (u i)) p (fun i => signal ν t (u i)) := by
  let L := price t ρ K
  have hL : 0 < L := price_pos t ρ hK
  have hl := late t hu
  have hn := hl.eventually (eventually_ge_atTop 4)
  obtain ⟨C,_,hC⟩ := History.Moment.fourth hν hρ hr hL
  have hc := Barrier.Compact.truncate (ν := ν) (C := C) hl (by
    filter_upwards [hm,hn,hl.eventually hC] with i hi h₁ h₂
    have hx := retained hν hρ hK ht h₁ hi
    exact h₂ hx.1 hx.2)
  intro ε hε
  obtain ⟨c,hc',G,hG⟩ := hc _ (div_pos hε hL)
  refine ⟨L*c,mul_pos hL hc',fun i => (ratio ν t (u i)/L) • G i,?_⟩
  filter_upwards [hm,hn,hG] with i hi h₁ h₂
  have hα := ratio_pos hν t (u i)
  have hβ := ratio_bound hν hρ hK ht h₁ hi
  refine ⟨⟨((ratio ν t (u i)/L) • G i).continuous.measurable,fun σ => ?_⟩,?_,?_⟩
  · rw [ContinuousMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (div_pos hα hL)]
    exact (mul_le_of_le_one_right (div_pos hα hL).le (h₂.1.2 σ)).trans
      ((div_le_one hL).mpr hβ)
  · intro σ τ he
    exact congrArg ((ratio ν t (u i) / L) • ·) (h₂.2.1 he)
  rw [signal,vector_smul,vector_smul,smul_smul,
    show L*c*(ratio ν t (u i)/L) = ratio ν t (u i)*c by field_simp,
    mul_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hα]
  exact (mul_le_mul hβ h₂.2.2 (norm_nonneg _) hL.le).trans_eq (mul_div_cancel₀ _ hL.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp
end
