module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Bounds

/-! All permitted edges outside the two moving diagonals lie in a
compact set off the diagonal. Inversion puts every reflected endpoint
strictly outside the unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

namespace Initial

private theorem edge_cap (Δ : ℝ) {T : Set Location} (hc : IsCompact T)
    (hv : ∀ p ∈ T, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2) :
    ∃ C, ∀ p ∈ T, edge Δ p.1 p.2 ≤ C := by
  have h : ContinuousOn (fun p : Location => edge Δ p.1 p.2) T := by
    intro p hp
    obtain ⟨hx,hy,he⟩ := hv p hp
    have hl : ContinuousAt (fun q : Location => radius q.1) p :=
      (continuous_radius.comp continuous_fst).continuousAt
    have hr : ContinuousAt (fun q : Location => radius q.2) p :=
      (continuous_radius.comp continuous_snd).continuousAt
    have hd : ContinuousAt (fun q : Location => radius (q.1-q.2)) p :=
      (continuous_radius.comp (continuous_fst.sub continuous_snd)).continuousAt
    exact (((hl.rpow_const (Or.inl (radius_pos hx).ne')).mul
      (hr.rpow_const (Or.inl (radius_pos hy).ne'))).mul
      (hd.rpow_const (Or.inl (radius_pos (sub_ne_zero.mpr he)).ne'))).continuousWithinAt
  obtain ⟨C,hC⟩ := hc.bddAbove_image h
  exact ⟨C,fun p hp => hC (Set.mem_image_of_mem _ hp)⟩

theorem bounds (Δ : ℝ) {a : Sheet} (R : Region a) (hne : R.site.Nonempty) :
    ∃ M, Bounds Δ M R := by
  obtain ⟨⟨u,v⟩,hu,hv⟩ := hne
  have hd (x : Point 2) (hx : x ∈ R.left ∪ R.right) :
      x ≠ 0 ∧ radius x < 1 ∧ ∀ i, x ≠ a.z i := by
    rcases hx with hx | hx
    · have h := R.valid x hx v hv
      exact ⟨h.2.1 (Fin.castAdd _ 0),h.2.2 (Fin.castAdd _ 0),
        (Fin.append_injective_iff.mp h.1).2.2 0⟩
    · have h := R.valid u hu x hx
      exact ⟨h.2.1 (Fin.castAdd _ 1),h.2.2 (Fin.castAdd _ 1),
        (Fin.append_injective_iff.mp h.1).2.2 1⟩
  have ha (x : Point 2) (hx : x ∈ R.all) : x ≠ 0 ∧ radius x < 1 := by
    rcases hx with hx | ⟨i,rfl⟩
    · exact ⟨(hd x hx).1,(hd x hx).2.1⟩
    exact ⟨a.good.2.1 i,a.good.2.2 i⟩
  have hw := R.compact_left.union R.compact_right
  have hz := Set.finite_range a.z
  have hA : IsCompact R.all := hw.union hz.isCompact
  have hi : ContinuousOn inversion R.all :=
    fun x hx => (inv_continuousAt (ha x hx).1).continuousWithinAt
  have hm : ContinuousOn (fun x => (mass Δ x)⁻¹) R.all := by
    intro x hx
    have h := continuous_radius.continuousAt (x := x)
    exact ((h.rpow_const (p := Δ) (Or.inl (radius_pos (ha x hx).1).ne')).inv₀
      (mass_pos Δ (ha x hx).1).ne').continuousWithinAt
  obtain ⟨B,hB⟩ := hA.bddAbove_image hm
  let F := (fun p : Fin a.n × Fin a.n => (a.z p.1,a.z p.2)) '' {p | p.1 ≠ p.2}
  have hF : IsCompact F := ((Set.toFinite {p : Fin a.n × Fin a.n | p.1 ≠ p.2}).image
    (fun p => (a.z p.1,a.z p.2))).isCompact
  let T := ((inversion '' R.all) ×ˢ R.all) ∪ R.site ∪
    ((R.left ∪ R.right) ×ˢ Set.range a.z) ∪ F
  have ht : IsCompact T := ((((hA.image_of_continuousOn hi).prod hA).union R.site_compact).union
    (hw.prod hz.isCompact)).union hF
  obtain ⟨C,hC⟩ := edge_cap Δ ht (by
    rintro ⟨x,y⟩ (((⟨⟨w,hw',rfl⟩,hy⟩ | ⟨hx,hy⟩) | ⟨hx,⟨i,rfl⟩⟩) | ⟨⟨i,j⟩,hij,hxy⟩)
    · obtain ⟨hn,hr⟩ := ha w hw'
      refine ⟨inv_ne hn,(ha y hy).1,?_⟩
      have h : 1 < radius (inversion w) := by
        rw [inv_radius hn]
        exact (one_lt_inv₀ (radius_pos hn)).mpr hr
      exact fun (he : inversion w = y) => h.not_ge (by rw [he]; exact (ha y hy).2.le)
    · exact ⟨(hd x (.inl hx)).1,(hd y (.inr hy)).1,R.separated hx hy⟩
    · exact ⟨(hd x hx).1,a.good.2.1 i,(hd x hx).2.2 i⟩
    · cases hxy
      exact ⟨a.good.2.1 i,a.good.2.1 j,a.good.1.ne hij⟩)
  let M := max 1 (max B C)
  have hBM : B ≤ M := (le_max_left ..).trans (le_max_right ..)
  have hCM : C ≤ M := (le_max_right ..).trans (le_max_right ..)
  refine ⟨M,le_max_left ..,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (div_le_iff₀ (mass_pos Δ (ha x hx).1)).mp (by
      rw [one_div]
      exact (hB (Set.mem_image_of_mem _ hx)).trans hBM)
  · intro x hx y hy
    exact (hC (inversion x,y) (.inl (.inl (.inl ⟨Set.mem_image_of_mem _ hx,hy⟩)))).trans hCM
  · intro x hx y hy
    exact (hC (x,y) (.inl (.inl (.inr ⟨hx,hy⟩)))).trans hCM
  · intro x hx i
    exact (hC (x,a.z i) (.inl (.inr ⟨hx,i,rfl⟩))).trans hCM
  · intro i j hij
    exact (hC (a.z i,a.z j) (.inr ⟨(i,j),hij,rfl⟩)).trans hCM

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
