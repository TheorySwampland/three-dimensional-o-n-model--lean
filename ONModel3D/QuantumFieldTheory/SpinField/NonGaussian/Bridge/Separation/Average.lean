module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Shell

/-! Shell averages with weights G(z)/m. An upper bound on the mixed
centered moment forces a lower bound on the mass at the remote end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Shells

open Filter
open scoped Topology

variable {G : Site → ℝ} (S : Shells G)

def weight (n : ℕ) (x : Site) := G x / ∑ z ∈ S.s n, G z

def avg (n : ℕ) : Test := fun f => ∑ x ∈ S.s n, S.weight n x * f x

theorem weight_pos (n : ℕ) (x : Site) : 0 < S.weight n x := div_pos (S.pos x) (S.mass n)

theorem finite (n : ℕ) : FiniteTest (S.avg n) :=
  ⟨S.s n, S.weight n,fun x _ => (S.weight_pos n x).le,fun _ => rfl⟩

theorem constant (n : ℕ) (c : ℝ) : S.avg n (fun _ => c) = c := by
  rw [avg,← Finset.sum_mul]
  simp only [weight,← Finset.sum_div,div_self (S.mass n).ne',one_mul]

theorem on_shell (n : ℕ) {f g : Site → ℝ} (h : ∀ x ∈ S.s n, f x ≤ g x) :
    S.avg n f ≤ S.avg n g :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (S.weight_pos n x).le

theorem upper (n : ℕ) {f : Site → ℝ} {c : ℝ} (h : ∀ x ∈ S.s n, f x ≤ c) :
    S.avg n f ≤ c :=
  (S.on_shell n (g := fun _ => c) h).trans_eq (S.constant _ _)

theorem affine (n : ℕ) (c : ℝ) (f : Site → ℝ) :
    S.avg n (fun x => c - f x) = c - S.avg n f := by
  conv_rhs => lhs; rw [← S.constant n c]
  simp only [avg,mul_sub,Finset.sum_sub_distrib]

theorem scaled (n : ℕ) (c : ℝ) (f : Site → ℝ) :
    S.avg n (fun x => c * f x) = c * S.avg n f := by
  rw [avg,avg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem translated :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n, ∀ z ∈ S.s n, S.avg n (fun x => G (x-z) / G x) ≤ A := by
  obtain ⟨A,ha,hb⟩ := S.bound
  refine ⟨A,ha,fun n z hz => ?_⟩
  refine le_trans ?_ ((div_le_iff₀ (S.mass n)).mpr (hb n z hz))
  rw [Finset.sum_div]
  refine le_of_eq (Finset.sum_congr rfl fun x _ => ?_)
  rw [weight,mul_comm,div_mul_div_cancel₀ (S.pos x).ne']

/-- The mixed bound holds with the inner site fixed first. No uniformity
in that site is required when the second shell escapes. -/
theorem lower {E : Site → Site → ℝ} {u : Site → ℝ} {l d D : ℝ}
    {p : Filter ℕ} [p.NeBot] (hp : p ≤ atTop)
    (hE : Positive E) (hs : ∀ x y, E x y = E y x)
    (hd : ∀ n, pair E (S.avg n) (S.avg n) ≤ D)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in cofinite, ∀ᶠ w in cofinite, E z w ≤ l + ε - u w)
    (ht : Tendsto (fun n => S.avg n u) p (𝓝 d)) : d ≤ l := by
  by_contra! h
  let ε := (d-l)/3
  have he : 0 < ε := by unfold ε; linarith
  have ha : l + 2*ε < d := by unfold ε; linarith
  refine positive_clash (p := p) hE hs he S.finite hd ?_
  filter_upwards [(S.escape _ (hc ε he)).filter_mono hp] with i hi
  have hw := (eventually_all_finset (S.s i)).mpr fun x hx =>
    S.escape _ (hi x hx)
  filter_upwards [hw.filter_mono hp,ht.eventually (lt_mem_nhds ha)] with j hj hu
  refine S.upper i fun x hx => ?_
  have ht' := S.on_shell j (f := E x) (g := fun w => l + ε - u w) (hj x hx)
  rw [S.affine] at ht'
  change l + 2*ε < S.avg j u at hu
  exact ht'.trans (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Shells
end
