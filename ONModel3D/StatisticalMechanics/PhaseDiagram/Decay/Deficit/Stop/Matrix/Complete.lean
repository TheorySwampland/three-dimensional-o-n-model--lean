module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Access

/-! Matrix thresholds and the sequence of improvements at a fixed common stop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Filter Ladder Report Finset Endpoint


variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {K J R m n : ℕ} {κ A s w : ℝ} {P : Protocol ↥(slab s w R) K}
  {ι : Type} [Fintype ι] {𝒯 : Test i j ν R (firstOrder κ n) J A P ι}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {E : Setup 𝒯 g m (pairRadius κ n)} {S : Low.Stop E.board.T}
  {act : ℕ → Record K → Prop} {γ : Fin K → Record K → ℝ}
  {p δ d D C B X l ζ C₀ a H : ℝ}

variable {c : ℝ}

theorem complete (hκ : 0 < κ) (hp : 2 ≤ p) (hδ : 0 < δ)
    (hpδ : 8 ≤ δ*p) (hpk : 20 ≤ p*κ/10^5)
    (ha : 0 ≤ a) (hC : 3 ≤ C) (hH : 0 ≤ H) (haccess : Access a C) (hdrift : DriftCost H)
    (hn : 240 ≤ n) (hn' : initialCost κ c n ≤ radius κ n)
    (h : Improve n κ A p δ d D l ζ C₀ c a C H)
    (hs : Board.AtStop (P := E.board) S act) (hset : SettingAt E act γ δ d D l)
    (hi : Board.Ready (P := E.board) S (fixed 𝒯) a δ)
    (hQ : ∀ x ω, |E.board.Q x ω| ≤ 1) (hm : Many R J m (pairRadius κ n) l δ)
    (hw : ∀ k : Fin K, ∀ ξ, k.val < S.time ξ → E.board.T.wide k.val ξ (fun _ => 1) ≤ 2)
    (hstart : E.board.Start δ (initialCost κ c n))
    (hf : S.chance.tree.moment 1 (fun ξ => failure 𝒯 (S.time ξ) ξ) ≤ shrink κ n * (fee n/8)) :
    Complete E S act γ a C p δ ζ C₀ := by
  have hp' := zero_lt_two.trans_le hp
  have hn₀ : 1 ≤ n := by omega
  have ht : 0 < fee n/8 := div_pos (fee_pos hn₀) (by norm_num)
  let X := E.board.price (fixed 𝒯) a S
  let W := X.tests hp' δ ht
  have he := radius_le hκ hn₀
  refine ⟨W,(X.cost_tests hp' δ ht hpδ (shrink_pos _ hn₀) (shrink_le hκ hn₀)).trans
    (shrink_fee hn hpk),E.board.reached (fixed 𝒯) a δ S hp' ht,?_⟩
  intro B hB hb
  have h₁ := haccess hi (one_le_two.trans hp) hδ.le hB hb
  refine ⟨h₁,fun hl => ?_⟩
  have h₂ := hi.heat hB hb hm rfl hQ hw hset.gain hl he
  refine ⟨enlarge_heat hB hC h₂,fun hd => ?_⟩
  have h₃ := hdrift hs hp' (zero_le_one.trans hB) he hd
  have h₄ := Board.budget hs hp hδ.le hB ha hH hstart (hn'.trans he) h₁ h₂ h₃ hi hb
  exact h hp' ht hset h₄ hstart hl hd hf

theorem prepare (hκ : 0 < κ) (hκ' : κ ≤ 1) (hp : 2 ≤ p) (hδ : 0 < δ)
    (hpδ : 8 ≤ δ*p) (hpk : 20 ≤ p*κ/10^5)
    (ha : 0 ≤ a) (hC : 3 ≤ C) (hH : 0 ≤ H) (haccess : Access a C) (hdrift : DriftCost H)
    (hn : 240 ≤ n) (hn' : initialCost κ c n ≤ radius κ n)
    (h : Improve n κ A p δ d D l ζ C₀ c a C H) :
    Prepared n κ A p δ d D l ζ C₀ c a C := by
  intro N i j ν K J R m s w P ι _ 𝒯 g E act γ z u S hset hi hQ hm hw hstart hstatic
  obtain ⟨_,hstatic⟩ := hstatic
  have hs : Board.AtStop (P := E.board) S act := ⟨u.known,fun _ => rfl⟩
  have hr : Board.Ready (P := E.board) S (fixed 𝒯) a δ :=
    fun ξ k hk => hi k ξ ((u.step E.keep E.reg).mp hk)
  have he : E.board.Start δ (initialCost κ c n) := by
    unfold initialCost
    rw [← hw]
    exact hstart
  have hf := (failure_moment hstatic E.keep E.reg u).trans (fixed_fee hn hκ')
  exact complete hκ hp hδ hpδ hpk ha hC hH haccess hdrift hn hn' h hs hset hr hQ hm
    (u.wide E.keep E.reg) he hf

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
