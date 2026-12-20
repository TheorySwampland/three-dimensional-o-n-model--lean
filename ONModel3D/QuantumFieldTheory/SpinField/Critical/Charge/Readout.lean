module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Wire
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Tangent

/-! Zeroing all contracted coordinates implements complementary exponent
matching. Every coefficient is counted once, including the empty assignment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {τ : ι ↪ ι} {R B : Finset ι} {x : ι → ℝ}

omit [DecidableEq ι] in
theorem value_on (w : Poly ι) (hx : ∀ i ∉ B, x i = 0) :
    value w x = ∑ s ∈ B.powerset, w s * ∏ i ∈ s, x i := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro s _ hs
  have h : ∃ i ∈ s, i ∉ B := by
    by_contra! h
    exact hs (Finset.mem_powerset.mpr fun _ hi => h _ hi)
  obtain ⟨i,hi,hi'⟩ := h
  rw [Finset.prod_eq_zero hi (hx _ hi'),mul_zero]

theorem value_wire (w : Poly ι) (hr : R ⊆ B) (hd : Disjoint B (R.map τ))
    (hx : ∀ i ∉ B \ R, x i = 0) :
    value (mix (directions τ R) w) x =
      ∑ u ∈ B.powerset, w ((R \ u).map τ ∪ u) * ∏ i ∈ u \ R, x i := by
  have hs : Disjoint (B \ R) R := Finset.disjoint_sdiff.symm
  have he := sum_split hs (fun u => w ((R \ u).map τ ∪ u) * ∏ i ∈ u \ R, x i)
  rw [Finset.sdiff_union_of_subset hr] at he
  rw [value_on _ hx,he]
  refine Finset.sum_congr rfl fun s hs' => ?_
  have hsb := Finset.mem_powerset.mp hs'
  have hsd := hs.mono_left hsb
  have hsd' := hd.mono_left (hsb.trans Finset.sdiff_subset)
  rw [mix_wire _ (hd.mono_left hr) hsd hsd',Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hst : R \ (s ∪ t) = R \ t := by
    rw [Finset.sdiff_union_distrib,Finset.sdiff_eq_self_of_disjoint hsd.symm,
      Finset.inter_eq_right.mpr Finset.sdiff_subset]
  have hts : (s ∪ t) \ R = s := by
    rw [Finset.union_sdiff_distrib,Finset.sdiff_eq_self_of_disjoint hsd,
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.mem_powerset.mp ht),Finset.union_empty]
  rw [hst,hts]

omit [Fintype ι] in
theorem tensor_at_union {s t S : Finset ι} (hs : s ⊆ S) (ht : Disjoint t S)
    (f g : Poly ι) : tensor S f g (s ∪ t) = f s * g t := by
  rw [tensor,Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr hs,
    Finset.disjoint_iff_inter_eq_empty.mp ht,Finset.union_empty,Finset.union_sdiff_distrib,
    Finset.sdiff_eq_empty_iff_subset.mpr hs,Finset.sdiff_eq_self_of_disjoint ht,Finset.empty_union]

def readout (τ : ι ↪ ι) (R B : Finset ι) (f g : Poly ι) (x : ι → ℝ) : ℝ :=
  ∑ u ∈ B.powerset, f ((R \ u).map τ) * g u * ∏ i ∈ u \ R, x i

theorem value_wire_tensor (f g : Poly ι) (hr : R ⊆ B) (hd : Disjoint B (R.map τ))
    (hx : ∀ i ∉ B \ R, x i = 0) :
    value (mix (directions τ R) (tensor (R.map τ) f g)) x = readout τ R B f g x := by
  rw [value_wire _ hr hd hx,readout]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [tensor_at_union (Finset.map_subset_map.mpr Finset.sdiff_subset)
    (hd.mono_left (Finset.mem_powerset.mp hu))]

theorem ray_readout {f g : Poly ι} {d e : ℕ} (hr : R ⊆ B) (hd : Disjoint B (R.map τ))
    (hf : Regular d f) (hg : Regular e g) (hs : Supported (R.map τ) f)
    (ht : Supported B g) (hk : R.card ≤ d + e) {r a : ι → ℝ}
    (hr0 : 0 ≤ r) (ha0 : 0 ≤ a) (hr' : ∀ i ∉ B \ R, r i = 0) (ha' : ∀ i ∉ B \ R, a i = 0) :
    RayBound (fun t : ℝ => readout τ R B f g (r + t • a)) := by
  have he (t : ℝ) := value_wire_tensor (x := r + t • a) f g hr hd
    (fun i hi => by simp [hr' i hi,ha' i hi])
  simp_rw [← he]
  have hw := hf.tensor hg hs (ht.mono (Finset.subset_compl_iff_disjoint_right.mpr hd))
  have hc : d + e = (directions τ R).length + (d+e-R.card) := by rw [length_directions]; omega
  rw [hc] at hw
  exact hw.ray (directions_nonneg _ _) hr0 ha0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
