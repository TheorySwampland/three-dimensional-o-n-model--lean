module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Limit.Window
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Good.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Score.Contact

/-! Uniform readings on the sequence of outer boxes of radius n^8. The
inner reference radius 2n is independent of the prescribed exterior spins.
A single outer box then suffices for the Laplace comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Limit

open Filter ExternalField
open LeeYang (mean prior)
open ShortArm.Flag (Bond)
open Cut (mass contacts outer)

variable {N : ℕ+} {β h : ℝ} {a j : Fin N} {S Λ : Finset Site} {b w : Profile N}
    {B D : Finset Bond} {F : Pattern N Λ → ℝ} {c C ε t : ℝ} {r R : ℕ}

theorem uniform (hβ : 0 < β) (haj : a ≠ j) (hdec : Score.Decay β a j h)
    (hm : Compare.Match β a j h) (hf : Cut.Free β a j h) (he : Cut.Exchange β a)
    (hs : ∀ x ∉ S, b x = 0) (ha : ∀ x, b x a = 0) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ τ : SpinConfiguration N,
      |Window.read β j h S b (n^8) τ - reference β j h b (2*n)| ≤ ε := by
  have hg := Good.eventually hf he haj hm hs ha (half_pos hε)
  filter_upwards [hg,hdec,radii S,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (Real.exp (Compare.weight S b)/(ε/2))] with n hn hd hr hn' hc τ
  let w := Window.profile β j h (box (n^8)) τ
  have hw := interior β j h (n^8) τ
  have he' := hn (2*n) (n^8) le_rfl hr.1.le hr.1 w hw
  have ht := (Score.total_contacts hβ.le a (n^8) (2*n) w).trans
    (mul_le_mul_of_nonneg_right (hd w hw)
      (LeeYang.partition_pos (Mixed.continuous_action _ _ _ _)).le)
  refine (read_bound hβ.le hs hr.2 τ (half_pos hε).le he' ht).trans ?_
  have hb : Real.exp (Compare.weight S b) * (1/(n:ℝ)) ≤ ε/2 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm (ε/2)]
    exact (div_le_iff₀ (half_pos hε)).mp hc
  exact (add_le_add le_rfl hb).trans_eq (add_halves _)

theorem laplace (hβ : 0 < β) (haj : a ≠ j) (hdec : Score.Decay β a j h)
    (hm : Compare.Match β a j h) (hf : Cut.Free β a j h) (he : Cut.Exchange β a) :
    Window.Laplace β a j h := by
  intro S
  refine ⟨1,zero_lt_one,?_⟩
  intro b hs ha _ ε hε
  obtain ⟨n,hn⟩ := (uniform hβ haj hdec hm hf he hs ha (half_pos hε)).exists
  refine ⟨n^8,fun τ τ' => ?_⟩
  refine (abs_sub_le _ (reference β j h b (2*n)) _).trans ?_
  rw [abs_sub_comm _ (Window.read _ _ _ _ _ _ τ')]
  exact (add_le_add (hn τ) (hn τ')).trans_eq (add_halves _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Limit
end
