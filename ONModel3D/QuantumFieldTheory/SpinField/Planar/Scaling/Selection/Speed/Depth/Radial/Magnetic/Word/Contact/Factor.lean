module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform estimates on the ordinary words and the inverse entries
pass to the scalar graph readings. No per-factor constant depending
on the degree is included in the coarse graph exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Filter Asymptotics Finset Meet Meet.Weight
open Network Real
open scoped Topology

variable {κ : Type} [Fintype κ]
    {a₁ a₂ b₁ b₂ : ℝ} {Δ : ℝ} {c : κ → Eliminate.Label a₁ a₂ →₀ ℝ}
    {d : κ → Eliminate.Label b₁ b₂ →₀ ℝ} {F : Flow.Frame κ} {β : ℝ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {A : ℕ → ℝ} {N : ℕ → ℕ} {C : ℝ} {a : Arm.Rate}
    {g : ℕ → ℕ → ∀ t : F.Tone, X → Slot t → WordJet.Direction}
    {r : ℕ → F.Tone → ℝ}

theorem paid (Δ : ℝ) (c : κ → Eliminate.Label a₁ a₂ →₀ ℝ)
    (d : κ → Eliminate.Label b₁ b₂ →₀ ℝ) (hA : 1 < F.protect) (hB : F.protect^2 < F.ratio.val)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ H ≥ (0:ℝ), ∀ t : F.Tone, (program Δ c d t).Paid (F.size t) K H := by
  obtain ⟨m,M,h⟩ := Cut.scheme_bound Δ c d
  let D := Cut.Wall.fee κ M
  have hD : 1 ≤ D := Cut.Wall.fee_ge _ _
  let L := 2 + (Cut.Wall.size m : ℝ)
  have hl : 0 ≤ L := by unfold L; positivity
  have h₀ := log_nonneg hD
  have h₁ := log_nonneg hK
  refine ⟨log D + log K * L,add_nonneg h₀ (mul_nonneg h₁ hl),fun t => ?_⟩
  have hv : Diagram.Valid F.protect F.ratio.val (Tree.drawing t.val.val) :=
    Flow.valid_draw hA.le (one_le_pow₀ F.period_gt.le) hB (fun _ => rfl) t.val.property.1
  refine ⟨_,_,(h _).program hv hA hB,?_⟩
  rw [Flow.endpoints_form,Flow.marks_form]
  let n := t.val.val.1 + Flow.count t.val.val.2 * Cut.Wall.size m
  change D ^ Flow.count t.val.val.2 * K^(n+1) ≤ _
  have hn : ((n+1:ℕ):ℝ) ≤ L * F.size t := by
    have hc := mul_le_mul_of_nonneg_right (Layer.count_le t)
      (Nat.cast_nonneg (α := ℝ) (Cut.Wall.size m))
    unfold n L
    push_cast
    linarith only [hc,endpoints t,show 1 ≤ F.size t from Flow.expense_nonneg _ _]
  rw [← exp_log (pow_pos (zero_lt_one.trans_le hD) _),
    ← exp_log (pow_pos (zero_lt_one.trans_le hK) _),← exp_add,log_pow,log_pow,
    exp_le_exp,add_mul,mul_assoc,mul_comm (log D),mul_comm (log K)]
  exact add_le_add (mul_le_mul_of_nonneg_right (Layer.count_le t) h₀)
    (mul_le_mul_of_nonneg_right hn h₁)

def read (Δ : ℝ) (c : κ → Eliminate.Label a₁ a₂ →₀ ℝ)
    (d : κ → Eliminate.Label b₁ b₂ →₀ ℝ)
    (g : ℕ → ℕ → ∀ t : F.Tone, X → Slot t → WordJet.Direction)
    (s j : ℕ) (t : F.Tone) (x : X) : WordJet.Direction :=
  (program Δ c d t).finish PowerSeries.C (g s j t x)

/-- The whole-graph hypothesis is confined to the comparison with the
bounded tree. The other estimates use the individual factors alone. -/
structure Factors (l : Filter ℕ) (F : Flow.Frame κ) (Δ : ℝ)
    (c : κ → Eliminate.Label a₁ a₂ →₀ ℝ) (d : κ → Eliminate.Label b₁ b₂ →₀ ℝ)
    (A : ℕ → ℝ) (N : ℕ → ℕ) (g : ℕ → ℕ → ∀ t : F.Tone, X → Slot t → WordJet.Direction)
    (r : ℕ → F.Tone → ℝ) (a : Arm.Rate) (C : ℝ) : Prop where
  initial : 1 ≤ C
  graded : ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
    ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), ∀ v, Arm.Graded (fun x => g s j t x v)
  measurable : ∀ k, ∀ᶠ s in l, ∀ j ≤ N s, ∀ x, ‖x‖ ≤ 1 →
    Measurable ((Layer.region F.size (A s) C j).indicator
      (fun t => PowerSeries.coeff k (read Δ c d g s j t x)))
  coarse : ∃ K ≥ (1:ℝ), ∀ k, ∀ ε > (0:ℝ), ∃ M ≥ (1:ℝ), ∀ᶠ s in l,
    ∀ t, F.size t ≤ A s → ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s),
    ∀ x, ‖x‖ ≤ 1 → (program Δ c d t).Sized (g s j t x) k K (M * Cut.Program.gain k j ε)
  actual : ∃ K ≥ (1:ℝ), ∃ b > (0:ℝ), ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
    ∃ u, r s t = (program Δ c d t).finish (RingHom.id ℝ) u ∧
      ∀ i, ∀ v ∈ (program Δ c d t).factors i,
        |PowerSeries.coeff 0 (g s (N s) t 0 v)| ≤ K^Cut.length v ∧ |u v| ≤ K^Cut.length v ∧
        |PowerSeries.coeff 0 (g s (N s) t 0 v) - u v| ≤ exp (-b*N s) * K^Cut.length v
  successive : ∀ k, ∃ D ≥ (1:ℝ), ∃ b > (0:ℝ), ∃ K ≥ (1:ℝ), ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
    ∀ j ∈ Ico (Meet.Weight.start D (F.size t)) (N s), ∀ x, ‖x‖ ≤ 1 →
      (program Δ c d t).Sized (g s j t x) k K (Cut.Program.gain k j b) ∧
      (program Δ c d t).Sized (g s (j+1) t x) k K (Cut.Program.gain k j b) ∧
      ∀ i, ∀ v ∈ (program Δ c d t).factors i, WordJet.testNorm k 1 (g s j t x v - g s (j+1) t x v)
        ≤ exp (-(2*b)*j) * K^Cut.length v
  tree : ∀ k, ∃ D ≥ (1:ℝ), ∃ b > (0:ℝ), ∃ L : ℝ, ∀ ε > (0:ℝ), ∃ J : ℕ,
    ∀ᶠ s in l, ∀ t, F.size t ≤ A s → ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (N s), J ≤ j →
      ∀ x, ‖x‖ ≤ 1 → a.Trial F k j t ε b L (read Δ c d g s j t x)

theorem Factors.stage (h : Factors l F Δ c d A N g r a C)
    (hA : 1 < F.protect) (hB : F.protect^2 < F.ratio.val) :
    ∃ H, Arm.Stage l F A N (read Δ c d g) r a C H := by
  obtain ⟨K,hK,hc⟩ := h.coarse
  have hw {K : ℝ} (hk : 1 ≤ K) : 1 ≤ 2*K := one_le_mul_of_one_le_of_one_le (by norm_num) hk
  obtain ⟨H,hH,hp⟩ := paid Δ c d hA hB (hw hK)
  refine ⟨H,h.initial,hH,?_,h.measurable,?_,?_,?_,h.tree⟩
  · filter_upwards [h.graded] with s hs t ht j hj
    exact Cut.Program.finish_graded (g := fun u x => g s j t x u) (hs t ht j hj) _
  · intro k ε hε
    obtain ⟨M,hM,hm⟩ := hc k ε hε
    refine ⟨M^k,pow_nonneg (zero_le_one.trans hM) k,?_⟩
    filter_upwards [hm] with s hs t ht j hj x hx
    exact (hp t).coarse hK hM hε.le (hs t ht j hj x hx)
  · obtain ⟨K,hK,b,hb,hg⟩ := h.actual
    obtain ⟨L,_,hl⟩ := paid Δ c d hA hB (hw hK)
    refine ⟨b,hb,L,?_⟩
    filter_upwards [hg] with s hs t ht
    obtain ⟨u,hu,he⟩ := hs t ht
    rw [hu]
    exact (hl t).recorded hK he
  intro k
  obtain ⟨D,hD,b,hb,K,hK,hd⟩ := h.successive k
  obtain ⟨L,_,hl⟩ := paid Δ c d hA hB (hw (hw hK))
  refine ⟨D,hD,b,hb,L,?_⟩
  filter_upwards [hd] with s hs t ht j hj x hx
  obtain ⟨h₁,h₂,h₃⟩ := hs t ht j hj x hx
  exact (hl t).successive hK hb.le h₁ h₂ h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
