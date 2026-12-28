module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Channel

/-! Reconstruction of the two central-difference stencils by the same
finite partition for the magnetic word and the reference pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical Finset

variable {n m H M : ℕ} {x : Fin n → Site} {a : Spacing}

theorem sum_levels (a : Spacing) (m M : ℕ) (z : Site) (G : ℕ → ℝ) :
    (∑ k ∈ levels a m M, if z ∈ offsets a m M (unpack k).1 then G k else 0) =
      if z ∈ region m M then ∑ c, G (pack (band a z,c)) else 0 := by
  rw [levels,sum_image pack_injective.injOn,blocks,sum_product]
  simp only [unpack_pack,mem_offsets]
  by_cases hz : z ∈ region m M
  · rw [ite_eq_left hz,sum_eq_single_of_mem (band a z) (mem_image_of_mem _ hz)]
    · simp [hz]
    · intro d _ hd
      simp [Ne.symm hd]
  simp [hz]

theorem leg (p : Layout m H M x) (a : Spacing) (hn : 0 < n) (v : Flow n)
    (b : Template) (i : Fin n) (y : Site) (Y : Channel → ℝ) :
    (∑ k ∈ (partition a m M b).levels,
      (partition a m M b).coefficient (window a m M p.pos hn v) x i k y *
        Y ((partition a m M b).channel k)) =
      if closest hn x y = i then ∑ c, term a (cut m M x) (v x) c y * Y c else 0 := by
  change (∑ k ∈ levels a m M, (if y - x i ∈ offsets a m M (unpack k).1 then
    length a (unpack k).1 (unpack k).2 * mask a m M hn v x i k (y - x i) else 0) *
      Y (unpack k).2) = _
  simp only [ite_mul,zero_mul,mask_mul]
  rw [sum_levels]
  by_cases hy : y - x i ∈ region m M
  · rw [ite_eq_left hy]
    simp only [unpack_pack]
    split <;> simp
  rw [ite_eq_right hy]
  split
  · symm
    exact sum_eq_zero fun c _ => mul_eq_zero_of_left
      (by_contra fun h => hy (p.support a (v x) i c h)) _
  rfl

theorem Layout.covers (p : Layout m H M x) (a : Spacing) (hn : 0 < n) (v : Flow n)
    (b : Template) :
    (partition a m M b).Covers (window a m M p.pos hn v) x := by
  intro y Y
  rw [sum_congr rfl (fun i _ => leg p a hn v b i y Y)]
  rw [sum_ite_eq,ite_eq_left (mem_univ _),Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [term,window]
  exact congrArg (_ + ·) (sum_comm)

theorem Layout.coordinates (p : Layout m H M x) (a : Spacing) (hn : 0 < n) (v : Flow n)
    (b : Template) :
    ∀ y ∈ Tail.cells (partition a m M b) (window a m M p.pos hn v) x, ∀ c : Channel,
      Tail.Coordinate (partition a m M b) (window a m M p.pos hn v) x y
        (fun d => if d = c then 1 else 0) :=
  (Tail.covers_iff ..).mp (p.covers a hn v b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
