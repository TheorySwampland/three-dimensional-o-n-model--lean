module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Volume
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Result
import ONModel3D.StatisticalMechanics.FixedCenter.Concentration
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Law
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Null

/-! Local neutral characters are products of nearest-neighbour charges.
Concentrate the auxiliary angle law on configurations with trivial bond
ratios. A positive Fourier coefficient forces the required current term.
This avoids choosing a coordinate presentation of a continuous character. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance

open Filter MeasureTheory PhaseDiagram PhaseDiagram.XY
open QuantumFieldTheory.SpinField.NonGaussian
open Bridge Separation
open scoped Topology

private theorem realized {I J : Type} [Fintype I] [Fintype J]
    (q : J → Charge I) (p : Charge I)
    (hp : ∀ z, (∀ i, q i z = 1) → p z = 1) :
    ∃ m : Current.Arrow J → ℕ, Current.monomial (Current.direction q) m = p := by
  let F (z : I → Circle) := ∑ i, re (q i z)
  have hc : Continuous F := continuous_finsetSum _ fun i _ =>
    continuous_re.comp (map_continuous _)
  have hm (z : I → Circle) (i : J) (_ : i ∈ Finset.univ) : re (q i z) ≤ re (q i 1) := by
    rw [map_one, show re 1 = 1 by simp [re]]
    exact (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
  have hv (z : I → Circle) (hz : F z = F 1) : re (p⁻¹ z) = 1 := by
    have ht (i : J) : q i z = 1 := by
      have he := (Finset.sum_eq_sum_iff_of_le (hm z)).mp hz i (Finset.mem_univ i)
      rw [map_one,re_eq_iff,inv_one] at he
      exact he.elim id id
    change re (p z)⁻¹ = _
    rw [hp z ht]
    simp [re]
  have h := FixedCenter.tendsto_tilted_of_max (product I) hc
    (continuous_re.comp (map_continuous p⁻¹)) (fun z => Finset.sum_le_sum (hm z)) hv
  obtain ⟨t,ht⟩ := (h.eventually (lt_mem_nhds zero_lt_one)).exists
  let A := fun _ : J => t
  have hW : FixedCenter.Four.Word.law q A = (product I).tilted (fun z => t * F z) := by
    unfold FixedCenter.Four.Word.law
    exact congrArg (product I).tilted (funext fun z => by
      simp only [FixedCenter.Four.Word.score,A,F,Pi.one_apply,mul_one,Finset.mul_sum])
  have hpos : 0 < XY.fourier q A p⁻¹ := by
    rw [← FixedCenter.Four.Word.integral_charge,hW]
    exact ht
  by_contra! hnone
  have hz : coefficient q A p⁻¹ = 0 := by
    rw [← (Current.hasSum_coefficient q A p⁻¹).tsum_eq]
    have hnone' (m : Current.Arrow J → ℕ) :
        Current.sector (Current.direction q) (Current.rate A) p⁻¹ m = 0 := by
      rw [Current.sector,ite_eq_right]
      exact fun he => hnone m (inv_mul_eq_one.mp he).symm
    simp only [hnone',tsum_zero]
  rw [XY.fourier,hz,zero_div] at hpos
  exact lt_irrefl _ hpos

private theorem sector_one {L : Finset LatticeBond} (m : Counts L)
    {z : Site → Circle} (h : ∀ e, bond L e z = 1) : sector L m z = 1 := by
  rw [sector,Current.monomial_apply]
  refine Finset.prod_eq_one fun a _ => ?_
  rw [Current.direction]
  split
  · rw [h,one_pow]
  · change ((bond L a.1 z)⁻¹) ^ m a = 1
    rw [h,inv_one,one_pow]

/-- Pick a finite set of bonds whose simultaneous alignment forces the
neutral character to be trivial. Only the support of the charge matters. -/
private theorem locks (p : Charge Site) (hp : ∀ b : Circle, p (fun _ => b) = 1) :
    ∃ L : Finset LatticeBond, ∀ z : Site → Circle, (∀ e, bond L e z = 1) → p z = 1 := by
  obtain ⟨S,hS⟩ := (Dipole.local_charge p).exists
  choose edges path hpath using reach
  let L := S.biUnion edges
  refine ⟨L,fun z hz => (hS z (fun _ => z 0) ?_).trans (hp _)⟩
  intro x hx
  have hh (e : ↥(edges x)) : bond (edges x) e z = 1 :=
    hz ⟨e.val,Finset.mem_biUnion.mpr ⟨x,hx,e.property⟩⟩
  have he := sector_one (path x) hh
  rw [hpath] at he
  exact div_eq_one.mp he

/-- Every neutral character has a finite nearest-neighbour realization.
The witness is independent of the inverse temperature. -/
theorem representation (p : Charge Site) (hp : ∀ b : Circle, p (fun _ => b) = 1) :
    ∃ (L : Finset LatticeBond) (m : Counts L), sector L m = p := by
  obtain ⟨L,hL⟩ := locks p hp
  have hr : Tendsto (region L) atTop atTop := tendsto_atTop.mpr (eventually_region L)
  obtain ⟨n,hn⟩ := (hr.eventually (Dipole.local_charge p)).exists
  have hh (z : ↥(region L n) → Circle) (hz : ∀ e, localBond L n e z = 1) :
      Arm.relabel (projection L n) p z = 1 :=
    hL (z ∘ projection L n) hz
  obtain ⟨m,hm⟩ := realized (localBond L n) (Arm.relabel (projection L n) p) hh
  rw [local_sector] at hm
  refine ⟨L,m,DFunLike.ext _ _ fun z => ?_⟩
  let w : Site → Circle := (z ∘ Subtype.val) ∘ projection L n
  have hw (x : Site) (hx : x ∈ region L n) : w x = z x :=
    congrArg z (proj_mem L n hx)
  have he : sector L m w = p w := DFunLike.congr_fun hm (z ∘ Subtype.val)
  rw [hn _ _ hw] at he
  refine Eq.trans ?_ he
  have hb (e : ↥L) : bond L e z = bond L e w := by
    obtain ⟨hx,hy⟩ := Current.mem_internal.mp (contained L n e.property)
    exact congrArg₂ (· / ·) (hw _ hx).symm (hw _ hy).symm
  rw [sector,Current.monomial_apply,Current.monomial_apply]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Current.direction]
  split
  · rw [hb]
  · exact congrArg (fun u => u⁻¹ ^ m a) (hb a.1)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance
end
