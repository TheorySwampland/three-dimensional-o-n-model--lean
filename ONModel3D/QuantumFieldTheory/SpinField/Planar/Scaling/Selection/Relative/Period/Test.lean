module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Discrete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Pull

/-! A common frame for drift and reciprocity. Higher pairings need
not converge. It is enough to compare the two possible insertions
of one measured period at each fixed finite jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Filter Module Terminal Measured MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open scoped Topology

variable {ι α : Type} [Fintype ι] {n M : ℕ} {F : ι → MvPowerSeries ι ℝ}
    {T : Observation ι α} {G : Table ι ℝ} {hz : ∀ i, constantCoeff (F i) = 0}

def Compare (D : Operator ι n) (K : ι → Column ι n) (B : ℕ → Table ι (Jet ℂ n)) : Prop :=
  ∀ i j, ∀ L : Dual ℂ (Jet ℂ n),
    Tendsto (fun s => L (Axis.pair (B s) (K i) (D (K j)) - Axis.pair (B s) (K j) (D (K i))))
      atTop (𝓝 0)

theorem symmetric (B : Table ι (Jet ℂ n)) (hs : ∀ i j, B i j = B j i)
    (u v : Column ι n) : Axis.pair B u v = Axis.pair B v u := by
  change (∑ i, ∑ j, u i * v j * B i j) = (∑ j, ∑ i, v j * u i * B j i)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [mul_comm (u i),hs]

theorem compare_of_axis {D : Operator ι n} (hd : Infinitesimal D)
    (K : ι → Column ι n) {B : ℕ → Table ι (Jet ℂ n)}
    (hs : ∀ s i j, B s i j = B s j i)
    {τ : ℝ} (ht : τ ≠ 0) (h : Axis.Along τ (1+D) B) : Compare D K B := by
  have hn : ((1+D)-1)^(n+1) = 0 := by rw [add_sub_cancel_left,nilpotent hd]
  intro i j L
  refine (h.transfer ht hn (K j) (K i) L).congr fun s => ?_
  rw [LinearMap.add_apply,LinearMap.add_apply,one_apply_eq_self,one_apply_eq_self,
    map_add,LinearMap.add_apply,map_add,add_sub_add_left_eq_sub,symmetric _ (hs s) (D (K j))]

variable [DecidableEq ι]

structure Test (F : ι → MvPowerSeries ι ℝ) (T : Observation ι α)
    (hz : ∀ i, constantCoeff (F i) = 0) (G : Table ι ℝ) (M : ℕ) where
  q : α → QuotientRing ι F M × QuotientRing ι F M
  K : Table ι (QuotientRing ι F M)
  B : ℕ → Table ι (QuotientRing ι F M)
  swap : ∀ s i j, B s i j = B s j i
  ordinary : ∀ i j, Tendsto (fun s => residue F M hz (B s i j)) atTop (𝓝 (G i j))
  sense : ∀ n ≤ M, ∀ ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n,
    let y := readPair ψ ∘ q
    Equation T (position ψ) y ∧ Frame ψ (generator T y) (project ψ K) ∧
      Compare (generator T y) (project ψ K) (fun s => project ψ (B s))

theorem Test.normal (t : Test F T hz G M) (i j : ι) :
    residue F M hz (t.K i j) = if i = j then 1 else 0 := by
  let ψ : QuotientRing ι F M →ₐ[ℝ] RealJet 0 :=
    (Algebra.ofId ℝ (RealJet 0)).comp (residue F M hz)
  have he := (t.sense 0 (Nat.zero_le _) ψ).2.1.base i j
  rw [project,RealJet.constant_val] at he
  have hc : RealJet.residue 0 (ψ (t.K i j)) = residue F M hz (t.K i j) :=
    (RealJet.residue 0).commutes _
  rw [hc] at he
  simpa only [Complex.ofReal_re,apply_ite Complex.re,Complex.one_re,Complex.zero_re] using
    congrArg Complex.re he

theorem Test.base (t : Test F T hz G M) (i j : ι) :
    Tendsto (fun s => residue F M hz (pull t.K (t.B s) i j)) atTop (𝓝 (G i j)) := by
  refine (t.ordinary i j).congr fun s => ?_
  rw [pull_map,pull_base _ t.normal]

theorem discrete (h : ∀ M, Nonempty (Test F T hz G M)) : Discrete F T := by
  intro M
  obtain ⟨t⟩ := h M
  exact ⟨M,le_rfl,t.q,fun n hn ψ =>
    ⟨(t.sense n hn ψ).1,project ψ t.K,(t.sense n hn ψ).2.1⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
