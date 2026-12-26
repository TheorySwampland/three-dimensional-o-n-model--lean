module

public import ONModel3D.StatisticalMechanics.Susceptibility.Bulk.Limit
public import ONModel3D.StatisticalMechanics.Susceptibility.Bulk.Scale
public import ONModel3D.StatisticalMechanics.Susceptibility.Bulk.Bound
public import ONModel3D.StatisticalMechanics.Susceptibility.Mass.Bound

/-! The homogeneous second-moment estimate in response/slice (1), in the
form used in response/annulus. This step applies to every N at least three. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bulk

open Filter

theorem moment {N : ℕ+} {β B : ℝ} {i j k : Fin N}
    (hN : 3 ≤ N.val) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hd : β ∈ divergenceSet N) (hA : Mass.Estimate N β)
    (hB : 0 < B) (hg : Response.Good N β B) :
    Annulus.Input β i j 2 := by
  obtain ⟨C,hC,hsel⟩ := selection
  obtain ⟨D,hD,havg⟩ := Mass.of_average hA hN hij hik hjk hd
  refine ⟨216*B*(1+C+C*D), by positivity, ?_⟩
  filter_upwards [hsel] with s hs h hh hh' he
  have hN' : 2 ≤ N.val := by omega
  obtain ⟨n,hn,hp,hJ,hQ⟩ := hs hN' hij hd.1 hh he
  have hm := havg h hh hh'
  rw [he] at hm
  apply le_of_mul_le_mul_left _ (pow_pos hh 2)
  apply (slice hN' hij hik hjk hd.1 hg hh hh' hn he).trans
  exact (mul_le_mul_of_nonneg_left (bound hp hC hD hm hJ hQ)
    (by positivity : 0 ≤ 216*B)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bulk
