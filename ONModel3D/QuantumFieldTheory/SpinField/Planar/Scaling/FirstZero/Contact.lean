module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact.Separate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Root
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Leading.Basic

/-! Comparison on separated supports suffices for every positive
source. A strict decrease of the number of intersecting pairs lets us
remove one contact at a time without any assertion about values of a
kernel on its singular set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact

open Critical Collision Ball QFTInfra.Foundation

variable {μ : FieldLaw 2} {T : RealTest →ₗ[ℝ] RealTest} {h r Δ : ℝ}
    {P N : List RealTest} {A : Source}

theorem all_words (hm : RegularLaw μ) (hs : Shape h r) (ht : Acts Δ T)
    (hu : UnitCovariance μ Δ) (hd : 0 < Δ) (hd' : Δ < 3/2) (hi : Invariant μ T)
    (hp : Within (axialBall h r) P) (hn : Within (axialBall h r) N) :
    diff μ T P N = 0 := by
  suffices ∀ k : ℕ, ∀ P N, Within (axialBall h r) P → Within (axialBall h r) N →
      bad (P++N) < k → diff μ T P N = 0 from this _ P N hp hn (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => exact fun _ _ _ _ he => (Nat.not_lt_zero _ he).elim
  | succ k ih =>
    intro P N hp hn he
    have hk := Nat.le_of_lt_succ he
    by_cases hdj : (P++N).Pairwise Apart
    · exact separate hm.products hs hi hp hn hdj
    rcases pair hdj with ⟨f,g,Q,hq,hfg⟩ | ⟨f,g,Q,hq,hfg⟩ | ⟨f,g,Q,R,hq,hr,hfg⟩
    · rw [diff_perm μ T hq (.refl N)]
      rw [bad_perm (hq.append_right N)] at hk
      exact same hm hs ht hu hd hd' (hp.perm hq) hn hfg
        (fun X Y hx hy hl => ih X Y hx hy (hl.trans_le hk))
    · rw [diff_swap, diff_perm μ T hq (.refl P)]
      rw [bad_perm List.perm_append_comm, bad_perm (hq.append_right P)] at hk
      rw [same hm hs ht hu hd hd' (hn.perm hq) hp hfg
        (fun X Y hx hy hl => ih X Y hx hy (hl.trans_le hk)), map_zero]
    · rw [diff_perm μ T hq hr]
      rw [bad_perm (hq.append hr)] at hk
      exact opposite hm hs ht hu hd hd' (hp.perm hq) (hn.perm hr) hfg
        (fun X Y hx hy hl => ih X Y hx hy (hl.trans_le hk))

theorem first_eq (hm : RegularLaw μ) (hs : Shape h r) (ht : Acts Δ T)
    (hu : UnitCovariance μ Δ) (hd : 0 < Δ) (hd' : Δ < 3/2) (hi : Invariant μ T)
    (ha : SupportedIn (axialBall h r) A) : first μ A = first μ (T ∘ A) := by
  have hw (k : ℕ) (i : Fin 2) : Within (axialBall h r) (List.replicate k (A i)) := by
    intro f hf
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hf
    exact ha.inside i
  have he : coefficient μ A = coefficient μ (T ∘ A) := by
    funext k
    have hh := all_words hm hs ht hu hd hd' hi (hw k 0) (hw k 1)
    rw [diff, List.map_replicate, List.map_replicate, sub_eq_zero] at hh
    rw [coefficient,coefficient,hh]
    rfl
  have hg : generator μ A = generator μ (T ∘ A) := by
    funext t
    rw [← series_sq hm ha.valid, ← series_sq hm (ht.supported hs ha).valid, series,series,he]
  rw [first_eq_leading,first_eq_leading,hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact
