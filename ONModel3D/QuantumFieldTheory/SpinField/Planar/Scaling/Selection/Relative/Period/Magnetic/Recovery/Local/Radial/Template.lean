module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Realization


/-! Build the finite detecting rows and inserted columns from
point observations. Real row coefficients and arbitrary jet column
coefficients are both allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open UniqueCFT.Rigidity.Arc (Jet)
open Power (diagonal shift pure)
open Module Finset
open scoped Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ}


open Network
variable {Ω : Type} [MeasurableSpace Ω]


open Network.Flow
variable {ι κ V O : Type} [Fintype ι] [Fintype κ] [AddCommGroup V] [Module (Jet ℂ n) V]
    {e : Basis ι ℝ (κ → (Jet ℂ n))} {a : Mark.Chain κ (Jet ℂ n) V} {q : (Jet ℂ n)} {w : Ω → ℝ}
    {arm sh : ℕ → N Ω →L[ℝ] N Ω}


theorem read_table_sum {α : Type} [Fintype α] (X : (Values n (N Ω)))
    (f : α → Values n (Table.Map Ω)) (c : α → ℝ) :
    Local.read X (∑ i, c i • f i) = ∑ i, c i • Local.read X (f i) := by
  simp only [read_eq,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,smul_eq_mul,
    sum_smul,smul_smul,Finset.smul_sum]
  simp only [sum_comm (s := (univ : Finset (Index n))) (t := (univ : Finset α))]

theorem read_mass_sum {α : Type} [Fintype α] (M : (Values n (N Ω)) →L[ℝ] (Values n (N Ω)))
    (X : α → (Values n (N Ω))) (f : Values n (Table.Map Ω)) :
    Local.read (M (∑ i, X i)) f = ∑ i, Local.read (M (X i)) f := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun L => ?_)
  rw [map_sub,map_sum,sub_eq_zero,← observe_eq,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => observe_eq _ _ _

structure Template (O : Type) (e : Basis ι ℝ (κ → (Jet ℂ n))) (a : Mark.Chain κ (Jet ℂ n) V)
    (q : (Jet ℂ n)) (w : Ω → ℝ) (arm sh : ℕ → N Ω →L[ℝ] N Ω)
    (r : ℕ) where
  state : Ω → V
  table : O → Values n (Table.Map Ω)
  view : O → V →ₗ[(Jet ℂ n)] (Jet ℂ n)
  inner : Fin r → Ω
  outer : Fin r → O
  right : ι → Fin r → (Jet ℂ n)
  left : κ → Fin r → ℝ
  high : ∀ i x, a.G x i = ∑ j, left i j • view (outer j) x
  low : ∀ i, a.F (e i) = ∑ j, right i j • state (inner j)
  weight : ∀ z, w z ≠ 0
  pull_arm : ∀ j f, ∃ g, ∀ x, N.eval _ (arm j x) f = N.eval _ x g
  pull_shrink : ∀ j f, ∃ g, ∀ x, N.eval _ (sh j x) f = N.eval _ x g
  fast : Radial.fast (fun k => graded q (k+1) (arm k))
  raw : ∀ o z k,
    Local.read (graded q k (sh k) (atom w (1,z))) (table o) =
      a.read (view o) (state z) k
  mark : ∀ o z k,
    Local.read (graded q (k+1) (arm k) (atom w (1,z))) (table o) =
      view o (a.marked k (state z))

variable {r : ℕ} (P : Template O e a q w arm sh r)

def Template.panel : Panel O e a q w arm sh where
  state := P.state
  table := P.table
  view := P.view
  column i := ∑ j, atom w (P.right i j,P.inner j)
  detectors i := ∑ j, P.left i j • P.table (P.outer j)
  weight := P.weight
  pull_arm := P.pull_arm
  pull_shrink := P.pull_shrink
  fast := P.fast
  null x hx i := by
    rw [read_table_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [hx,smul_zero]
  raw := P.raw
  mark := P.mark
  high z k i := by
    rw [read_table_sum,Mark.Chain.row,P.high]
    exact Finset.sum_congr rfl fun j _ => by rw [P.raw]; rfl
  low o k i := by
    rw [read_mass_sum,Mark.Chain.edge,LinearMap.comp_apply,P.low,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [graded_atom,P.mark,LinearMap.comp_apply,map_smul,map_smul,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
