module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Demand
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Local
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Green

/-! Large boxes read all short words like the free state. The legs and marks of an arrival state with full radii are then uniformly close to their limits on every ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Bridge (response pairResponse freeGraph)
open Bridge.Sector (residual)
open Bridge.Prediction (region mem_region)
open Bridge.Chain.Lattice (Bump smear smear_sum integrand cross_kernel arm_kernel crossLabel vertex armLabel pos neg word_law value_limit vertexLabel vertex_value)
open Bridge.Chain.Local (World Forked magnet uniform_cross uniform_leg)
open Harmonic (Label Limit.Joint)
open Harmonic.Spatial (point index)
open Height.Wave (Space)
open State Full
open StatisticalMechanics.PhaseDiagram.XY
open Qualification (amplitude amplitude_pos)
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α r M ε R : ℝ} {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ} {n L : ℕ}
  {a b : Point 2 → ℝ} {f h φ : Space → ℝ} {Λ : Finset Site} {o : Site}


/-- All words with at most six labels in a region which grows with the scale are close to their values in the free state. -/
def Faithful (ν : ProbabilityMeasure (SpinConfiguration 2)) : Demand := fun v o Λ =>
  region o (v*2^v) ⊆ Λ ∧ ∀ k ∈ Finset.range 7, ∀ (q : Fin k → Label) (x : Fin k → ↥Λ), (∀ i, (x i).val ∈ region o (v*2^v)) →
    |residual (freeGraph betaChi_pos.le Λ) 1 (pos q x) (neg q x)-Harmonic.value ν q fun i => (x i).val| ≤
      Harmonic.norm ν (2^v) q/((v:ℝ)+1)

theorem faithful_ample (hν : IsFreeBoundaryState betaChi ν) : (Faithful ν).Ample := by
  intro v o
  refine (eventually_ge_atTop (region o (v*2^v))).and ?_
  refine (eventually_all_finset _).mpr fun k _ => eventually_all.mpr fun q => ?_
  have h : ∀ y ∈ Fintype.piFinset fun _ : Fin k => region o (v*2^v), ∀ᶠ Λ : Finset Site in atTop,
      |Harmonic.value (freeLaw betaChi Λ) q y-Harmonic.value ν q y| ≤ Harmonic.norm ν (2^v) q/((v:ℝ)+1) := fun y _ => by
    have hn := Harmonic.norm_pos hν (2^v) q
    filter_upwards [Metric.tendsto_nhds.mp (value_limit hν q y) (Harmonic.norm ν (2^v) q/((v:ℝ)+1)) (by positivity)] with Λ hΛ
    rw [Real.dist_eq] at hΛ
    exact hΛ.le
  filter_upwards [(eventually_all_finset _).mpr h] with Λ hΛ x hx
  rw [word_law]
  exact hΛ _ (Fintype.mem_piFinset.mpr hx)

theorem faithful_leg (hν : IsFreeBoundaryState betaChi ν) (h : Faithful ν n o Λ) {x y : ↥Λ} (hx : x.val ∈ region o (n*2^n))
    (hy : y.val ∈ region o (n*2^n)) :
    |response (freeGraph betaChi_pos.le Λ) 1 x y-twoPoint ν (x.val-y.val)| ≤ axial ν (2^n)/((n:ℝ)+1) := by
  have hh := h.2 2 (by decide) ![.plus,.minus] ![x,y] fun i => by fin_cases i; exacts [hx,hy]
  have e₁ : residual (freeGraph betaChi_pos.le Λ) 1 (pos ![.plus,.minus] ![x,y]) (neg ![.plus,.minus] ![x,y]) =
      response (freeGraph betaChi_pos.le Λ) 1 x y := by
    rw [Bridge.Sector.residual_one,Bridge.response_one]
    congr 1
    rw [pos,neg,Fin.sum_univ_two,Fin.sum_univ_two]
    change Current.monomial evaluation ((1:ℕ)•Pi.single x 1+(0:ℕ)•Pi.single y 1)/
      Current.monomial evaluation ((0:ℕ)•Pi.single x 1+(1:ℕ)•Pi.single y 1) = _
    rw [one_smul,one_smul,zero_smul,zero_smul,add_zero,zero_add]
    simp [Current.monomial,Pi.single_apply]
  have e₂ : Harmonic.value ν ![.plus,.minus] (fun i => ((![x,y] : Fin 2 → ↥Λ) i).val) = twoPoint ν (x.val-y.val) := by
    rw [Harmonic.value,Harmonic.product,Fin.prod_univ_two,← Dipole.corr_dipole hν,div_eq_mul_inv]
    rfl
  have e₃ : Harmonic.norm ν (2^n) ![.plus,.minus] = axial ν (2^n) := by
    rw [Harmonic.norm,Harmonic.scale,Fin.prod_univ_two]
    exact Real.mul_self_sqrt (Threshold.axial_pos hν _).le
  rw [e₁,e₂,e₃] at hh
  exact hh

theorem faithful_cross (hν : IsFreeBoundaryState betaChi ν) (h : Faithful ν n o Λ) {x y z : ↥Λ} (hx : x.val ∈ region o (n*2^n))
    (hy : y.val ∈ region o (n*2^n)) (hz : z.val ∈ region o (n*2^n)) :
    |pairResponse (freeGraph betaChi_pos.le Λ) 1 x y z-vertex ν x.val y.val z.val| ≤
      axial ν (2^n)*amplitude ν (2^n)/((n:ℝ)+1) := by
  have hh := h.2 3 (by decide) vertexLabel ![x,y,z] fun i => by fin_cases i; exacts [hx,hy,hz]
  have e₁ : residual (freeGraph betaChi_pos.le Λ) 1 (pos vertexLabel ![x,y,z]) (neg vertexLabel ![x,y,z]) =
      pairResponse (freeGraph betaChi_pos.le Λ) 1 x y z := by
    rw [← Bridge.Sector.residual_pair _ (by exact zero_le_one)]
    congr 1
    · rw [pos,Fin.sum_univ_three]
      change (1:ℕ)•Pi.single x 1+(1:ℕ)•Pi.single y 1+(0:ℕ)•Pi.single z 1 = _
      rw [one_smul,one_smul,zero_smul,add_zero,add_comm]
    · rw [neg,Fin.sum_univ_three]
      change (0:ℕ)•Pi.single x 1+(0:ℕ)•Pi.single y 1+(2:ℕ)•Pi.single z 1 = _
      rw [zero_smul,zero_smul,zero_add,zero_add,two_nsmul]
  have e₂ : Harmonic.value ν vertexLabel (fun i => ((![x,y,z] : Fin 3 → ↥Λ) i).val) = vertex ν x.val y.val z.val := by
    rw [← vertex_value]
    congr 1
    funext i; fin_cases i <;> rfl
  have e₃ : Harmonic.norm ν (2^n) vertexLabel = axial ν (2^n)*amplitude ν (2^n) := by
    rw [Harmonic.norm,Harmonic.scale,Fin.prod_univ_three]
    change Real.sqrt (axial ν (2^n))*Real.sqrt (axial ν (2^n))*amplitude ν (2^n) = _
    rw [Real.mul_self_sqrt (Threshold.axial_pos hν _).le]
  rw [e₁,e₂,e₃] at hh
  exact hh

/-- The word of one leg as a sum. -/
theorem leg_sum (hν : IsFreeBoundaryState betaChi ν) (hA : Bump a M L) (n : ℕ) (z : Site) :
    smear ν n (fun _ : Unit => a) armLabel (fun _ => z) = (((2:ℝ)^n)^3*axial ν (2^n))⁻¹ *
      ∑ x ∈ box (L*2^n), a (point n x)*twoPoint ν (x-z) := by
  rw [smear_sum fun _ => hA]
  have h : ∑ x ∈ Fintype.piFinset (fun _ : Unit => box (L*2^n)), integrand ν n (fun _ : Unit => a) armLabel (fun _ => z) x =
      ∑ x ∈ box (L*2^n), a (point n x)*twoPoint ν (x-z)/axial ν (2^n) := by
    refine Finset.sum_nbij' (fun x => x ()) (fun x _ => x) ?_ ?_ ?_ ?_ ?_
    · exact fun x hx => Fintype.mem_piFinset.mp hx ()
    · exact fun x hx => Fintype.mem_piFinset.mpr fun _ => hx
    · exact fun x _ => rfl
    · exact fun x _ => rfl
    · intro x _
      rw [integrand,Fintype.prod_unique,arm_kernel hν]
      exact (mul_div_assoc ..).symm
  rw [h,← Finset.sum_div,Fintype.card_unit,pow_one,mul_inv,div_eq_inv_mul,← mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
