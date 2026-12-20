module

public import ONModel3D.StatisticalMechanics.Directional.Bond
public import ONModel3D.StatisticalMechanics.Directional.Product
public import ONModel3D.StatisticalMechanics.Directional.Choice

/-! Hilbert–Schmidt contraction for the noisy letters at any prescribed
spin pair. Width is chosen before the noise level, so the minimum
cell mass need not stay positive as the mesh shrinks. See
ising-ii/random.md, lines 86–91. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {δ β ε : ℝ}

namespace Cover

variable (C : Cover N δ)

theorem mean_edge_le (β ε : ℝ) (x y : Spin N) :
    (∑ z : C.Letter, C.report ε x z * ∑ w : C.Letter, C.report ε y w *
      (edge β x y z.1 w.1)^2) ≤ (kappa N β)^2 := by
  have h (a : Dir N) := C.dir_marginal ε y (fun b => (edge β x y a b)^2)
  simp only [h]
  rw [C.dir_marginal ε x (fun a => ∑ b : Dir N, freq b * (edge β x y a b)^2)]
  exact edge_le β x y

theorem mean_bond_le (hb : 0 ≤ β) (he : 0 < ε) (he1 : ε < 1) (x y : Spin N) :
    (∑ z, C.report ε x z * ∑ w, C.report ε y w * (C.bond β ε z w)^2) ≤ (C.bound β ε)^2 := by
  classical
  exact product_le (C.report ε x) (C.report ε y) (C.bond β ε) (fun z w => edge β x y z.1 w.1)
    (fun z => x ∈ C.good z) (fun w => y ∈ C.good w)
    (fun z => (C.report_pos he he1 x z).le) (fun w => (C.report_pos he he1 y w).le)
    (C.sum_report ε x) (C.sum_report ε y) (C.bond_nonneg hb ε) (kappa_nonneg N hb)
    (show 0 ≤ 12 * β * Real.sqrt δ + 3 * Real.sqrt (C.alpha β ε) by positivity) he.le
    (C.bond_le hb ε x y) (C.mean_edge_le β ε x y) (C.wrong_le he x) (C.wrong_le he y)

end Cover

structure Channel (N : ℕ+) (β : ℝ) where
  δ : ℝ
  C : Cover N δ
  ε : ℝ
  width_pos : 0 < δ
  width_le : δ ≤ 1
  noise_pos : 0 < ε
  noise_lt : ε < 1
  leak_lt : C.alpha β ε < 1
  contraction : 5 * C.bound β ε < 1

theorem exists_channel (h : 5 * kappa N β < 1) : Nonempty (Channel N β) := by
  obtain ⟨δ,hd,hd1,hb⟩ := choose_width (β := β) h
  obtain ⟨C⟩ := exists_cover N hd
  obtain ⟨ε,he,he1,ha,hc⟩ := choose_noise hb C.card_pos C.minMass_pos β
  refine ⟨⟨δ,C,ε,hd,hd1,he,he1,ha,?_⟩⟩
  rw [Cover.bound,← add_assoc]
  exact hc

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
