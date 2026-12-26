module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact.Trim
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact.Wick

/-! Move the vanishing remainder to the first positive slot, exchanging
the two signs when necessary. Only that row of the pairing estimate
must tend to zero uniformly over the moving unit-mass window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact

open Critical Collision Ball Filter MeasureTheory

variable {μ : FieldLaw 2} {T : RealTest →ₗ[ℝ] RealTest} {h r Δ : ℝ} {P N : List RealTest}

private theorem norm_swap (μ : FieldLaw 2) (T : RealTest →ₗ[ℝ] RealTest)
    (P N : List RealTest) : ‖diff μ T P N‖ = ‖diff μ T N P‖ := by
  rw [diff,diff,moment_swap μ P N,moment_swap μ (P.map T) (N.map T),
    ← map_sub,Complex.norm_conj]

private theorem row_tolerance {ε C : ℝ} (he : 0 < ε) (hc : 0 < C) (k : ℕ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ C ∧ 2 * (((k+1).factorial : ℝ) * (a * C^k)) < ε := by
  let M := 2 * ((k+1).factorial : ℝ) * C^k
  have hm : 0 < M := by unfold M; positivity
  let a := min C ((ε/2) / M)
  have hu : M * a ≤ ε/2 := (le_div_iff₀' hm).mp (min_le_right ..)
  refine ⟨a,lt_min hc (div_pos (half_pos he) hm),min_le_left ..,?_⟩
  exact (show 2 * (((k+1).factorial : ℝ) * (a * C^k)) = M * a from by
    unfold M; ring).trans_lt (hu.trans_lt (half_lt_self he))

theorem errors (hm : RegularLaw μ) (hs : Shape h r) (ht : Acts Δ T)
    (hu : UnitCovariance μ Δ) (hd : 0 < Δ) (hd' : Δ < 3/2)
    (hp : Within (axialBall h r) P) (hn : Within (axialBall h r) N) :
    Small (axialBall h r) (fun p s => diff μ T (p::s::P) N) ∧
      Small (axialBall h r) (fun p s => diff μ T (p::P) (s::N)) := by
  constructor
  · obtain ⟨C,hC,hb⟩ := prices hu hd hd' hp.windows hn.windows
    intro g hg s hr ε he
    obtain ⟨a,ha,hac,he'⟩ := row_tolerance he hC (P.length+1)
    filter_upwards [low hu hd hd' hg.1 hr hn.windows ha] with n hl p hw hw'
    have hrow : Row μ (s n) N a :=
      fun f hf => hl p hw.1 hw' f (List.mem_cons_of_mem p hf)
    have hswap : diff μ T (p::s n::P) N = diff μ T (s n::p::P) N := by
      simp only [diff,List.map_cons]
      rw [moment_comm_left μ p (s n),moment_comm_left μ (T p) (T (s n))]
    rw [hswap]
    exact (wick_diff hm hs ht hu (hr.inside hg n) (hp.cons hw) hn ha.le hac hrow
      (hb p hw.1 hw').1).trans_lt he'
  · obtain ⟨C,hC,hb⟩ := prices hu hd hd' hn.windows hp.windows
    intro g hg s hr ε he
    obtain ⟨a,ha,hac,he'⟩ := row_tolerance he hC N.length
    filter_upwards [low hu hd hd' hg.1 hr hp.windows ha] with n hl p hw hw'
    rw [norm_swap]
    exact (wick_diff hm hs ht hu (hr.inside hg n) hn (hp.cons hw) ha.le hac
      (hl p hw.1 hw') (hb p hw.1 hw').2).trans_lt he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact
