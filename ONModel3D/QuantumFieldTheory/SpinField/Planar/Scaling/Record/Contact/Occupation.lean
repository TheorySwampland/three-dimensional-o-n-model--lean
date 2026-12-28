module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Nearby
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Frame

/-! All the separated time marks in a fixed volume are estimated
at once. The free-graph insertion converges at fixed lattice sites,
so the volume threshold can be chosen before the center. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Filter NonGaussian Threshold Qualification Bridge Thermal.Length
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open IntegerCharge.Growth.History (State)
open scoped Topology

/-- Unrestricted marked mass, after summing the endpoints at a
macroscopic distance from the mark. -/
@[expose] def Occupation (ν : State) (V : Annulus) (U : ℝ) (N j : ℕ) : Prop :=
  ∀ x, (marked ν N j x).read (Nearby V j x) ≤ U * amplitude ν (2^j)

variable {ν : State} {V : Annulus} {p A U : ℝ} {j N : ℕ}

private theorem bound_centers (V : Annulus) (j : ℕ) :
    ∃ r : ℕ, ∀ x, ∀ e ∈ ends (V.a/2) (V.A+V.a/2) j x, x ∈ box r ∧ e ∈ window j := by
  obtain ⟨r,hr⟩ := exists_nat_gt ((1 + V.A + V.a/2) * 2^j)
  refine ⟨r,fun x e he => ?_⟩
  obtain ⟨h,ha,_⟩ := Finset.mem_filter.mp he
  have hu := Critical.mem_box_norm.mp (Finset.mem_product.mp h).1
  rw [Nat.cast_pow,Nat.cast_two] at hu
  have hx := norm_le_norm_sub_add x e.1
  rw [norm_sub_rev] at hx
  exact ⟨Critical.mem_box_norm.mpr (by linarith only [hr,ha.2,hu,hx]),h⟩

private theorem insert_bound (hν : IsFreeBoundaryState betaChi ν) (hU : 0 < U)
    (hb : ∀ x, ∀ e ∈ ends (V.a/2) (V.A+V.a/2) j x,
      fourPoint ν e.1 e.2 x x ≤ U * amplitude ν (2^j) * axial ν (2^j)) :
    ∀ᶠ N in atTop, ∀ x, ∀ e ∈ ends (V.a/2) (V.A+V.a/2) j x,
      insertion N e x ≤ U * amplitude ν (2^j) * axial ν (2^j) := by
  obtain ⟨r,hr⟩ := bound_centers V j
  have hp := mul_pos (mul_pos hU (amplitude_pos hν (2^j))) (axial_pos hν (2^j))
  suffices he : ∀ᶠ N in atTop, ∀ x ∈ box r, ∀ e ∈ ends (V.a/2) (V.A+V.a/2) j x,
      insertion N e x ≤ U * amplitude ν (2^j) * axial ν (2^j) from
    he.mono fun _ h x e hh => h x (hr x e hh).1 e hh
  refine (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun e he => ?_
  have ht : Tendsto (fun N => fourPoint (XY.freeLaw betaChi (box N)) e.1 e.2 x x)
      atTop (𝓝 (fourPoint ν e.1 e.2 x x)) := by
    rw [free_unique hν free_at_chi]
    exact tendsto_fourPoint betaChi_pos.le eventually_subset_box ..
  filter_upwards [ht.eventually_le_const (show fourPoint ν e.1 e.2 x x <
    2 * (U * amplitude ν (2^j) * axial ν (2^j)) by linarith only [hb x e he,hp])] with N hn
  unfold insertion
  split
  · exact (div_le_iff₀' two_pos).mpr hn
  exact hp.le

theorem occupation (hν : IsFreeBoundaryState betaChi ν)
    (hp : 1 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hm : 20 ≤ V.a * 2^V.L) :
    ∃ U : ℝ, 0 < U ∧ ∀ j ≥ V.L, ∀ᶠ N in atTop, Occupation ν V U N j := by
  obtain ⟨U,hU,h⟩ := three_site hν hp hA hg hm
  refine ⟨U,hU,fun j hj => ?_⟩
  filter_upwards [insert_bound hν hU (h j hj)] with N hn x
  let E := ends (V.a/2) (V.A+V.a/2) j x
  have he : E ⊆ window j := Finset.filter_subset _ _
  have hu := unit_pos hν j
  have hp := amplitude_pos hν (2^j)
  have ha := axial_pos hν (2^j)
  have hc : 0 < ((window j).card : ℝ) := pos_of_mul_pos_left (inv_pos.mp hu) ha.le
  change (marked ν N j x).read (fun u => u.1 ∈ E) ≤ _
  rw [marked_read hν x he]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ (hn x)) hu.le).trans ?_
  rw [nsmul_eq_mul,unit,inv_mul_le_iff₀ (mul_pos hc ha)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card he))
    (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
