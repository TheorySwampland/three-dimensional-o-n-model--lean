module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Column.Estimate

/-! Outer coordinates may be read at an arbitrary fixed set of vertices.
The approximating finite penalties keep the original ferromagnetic graph
and all existing exterior penalties. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column

open LeeYang Moderate Moderate.Compare Filter
open Large.Plane (energy)
open scoped Topology

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+}
  {a b : Fin N} {hab : a ≠ b} {J : E → ℝ} {g c : I → ℝ} {U : (I → Spin N) → ℝ}
  {R t : ℝ}

abbrev read (hab : a ≠ b) (H : (I → Spin N) → ℝ) (S : Finset I) (σ : I → Spin N)
    (F : (I → Spin N) → ℝ) := look hab H F S σ

variable (h : Easy hab J g U) (u v : E → I) (S : Finset I) (σ : I → Spin N)
include h

theorem look_projection (c : I → ℝ) :
    let L := read hab (energy a u v J g U) S σ
    L (projection c a) = ∑ i, c i * mag L a i := by
  obtain ⟨V,hV,ht⟩ := h.exists_limit u v S σ
  exact tendsto_nhds_unique (ht _ (continuous_projection c a))
    ((tendsto_finsetSum _ (fun i _ => (ht _ (continuous_coord i a)).const_mul (c i))).congr
      (fun n => (mean_projection ((hV n).continuous_energy u v) a c).symm))

theorem look_spread (c : I → ℝ) :
    let L := read hab (energy a u v J g U) S σ
    spread L b c = ∑ i, ∑ j, c i * c j * pair L b i j := by
  obtain ⟨V,hV,ht⟩ := h.exists_limit u v S σ
  exact tendsto_nhds_unique (ht _ ((continuous_projection c b).pow 2))
    ((tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ =>
      (ht _ ((continuous_coord i b).mul (continuous_coord j b))).const_mul (c i*c j)))).congr
      (fun n => (mean_spread ((hV n).continuous_energy u v) b c).symm))

theorem look_subgaussian (hc : ∀ i, 0 ≤ c i) (hR : 0 < R)
    (hk : spread (read hab (energy a u v J g U) S σ) b c ≤ R^2) (ht : |t| ≤ 1/(4*R)) :
    let L := read hab (energy a u v J g U) S σ
    L (fun η => Real.exp (t*projection c a η)) ≤
      Real.exp (t*L (projection c a) + 16*R^2*t^2) := by
  intro L
  obtain ⟨V,hV,hl⟩ := h.exists_limit u v S σ
  have hm := hl _ ((continuous_projection c b).pow 2)
  have hx := hl _ (continuous_projection c a)
  have he := hl _ (((continuous_projection c a).const_mul t).rexp)
  refine le_of_tendsto_of_tendsto he (((hx.const_mul t).add_const _).rexp) ?_
  filter_upwards [hm.eventually_lt_const
    (hk.trans_lt (by linarith only [sq_pos_of_pos hR] : R^2 < 2*R^2))] with n hn
  exact subgaussian_of_admits hab hc ((hV n).continuous_energy u v)
    (admits_shift (hV n) u v c) hR hn.le ht

theorem look_column (hc : ∀ i, 0 ≤ c i) (j : I)
    (hj : 0 < mag (read hab (energy a u v J g U) S σ) a j) :
    let L := read hab (energy a u v J g U) S σ
    mag L a j * (L (projection c a) - 4*(1+Real.log (1/mag L a j))*√(spread L b c)) ≤
      ∑ i, c i * test L a b i j := by
  intro L
  obtain ⟨V,hV,ht⟩ := h.exists_limit u v S σ
  let W n := mean (energy a u v J g (V n))
  have hm : Tendsto (fun n => mag (W n) a j) atTop (𝓝 (mag L a j)) :=
    ht _ (continuous_coord j a)
  have hs : Tendsto (fun n => spread (W n) b c) atTop (𝓝 (spread L b c)) :=
    ht _ ((continuous_projection c b).pow 2)
  have he (i : I) : Tendsto (fun n => test (W n) a b i j) atTop (𝓝 (test L a b i j)) := by
    have hw := ht _ ((continuous_coord i b).mul (continuous_coord j b))
    have hu := ht _ (((continuous_coord i a).mul (continuous_coord j a)).sub
      ((continuous_coord i b).mul (continuous_coord j b)))
    exact (hu.mul (hu.add (hw.const_mul 2))).sqrt
  have hl := (tendsto_const_nhds (x := (1:ℝ))).div hm hj.ne'
  have hg := (hl.log (one_div_pos.mpr hj).ne').const_add 1
  have hx := ht _ (continuous_projection c a)
  refine le_of_tendsto_of_tendsto (hm.mul (hx.sub ((hg.const_mul 4).mul hs.sqrt)))
    (tendsto_finsetSum _ fun i _ => (he i).const_mul (c i)) ?_
  filter_upwards [hm.eventually_const_lt hj] with n hn
  exact column (hV n) u v hc j hn

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column
end
