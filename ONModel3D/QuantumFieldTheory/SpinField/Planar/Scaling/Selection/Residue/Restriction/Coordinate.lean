module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Contact

/-! The raw table and the table on the magnetic arc agree below
the first nonzero drift coefficient. At that coefficient retain the
secant of the change of coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction

open Filter Meet Selection.Path FormalMultilinearSeries
open scoped Topology

variable {σ X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {l : Filter σ} {w : σ → ℝ} {m : ℕ} {a : FormalMultilinearSeries ℝ ℝ X}
  {raw : σ → FormalMultilinearSeries ℝ X V} {u : σ → FormalMultilinearSeries ℝ X X}
  {φ : σ → FormalMultilinearSeries ℝ X E} {Y : σ → FormalMultilinearSeries ℝ E V}
  {g : σ → FormalMultilinearSeries ℝ E E} {P : V →L[ℝ] E}
  {A : σ → FormalMultilinearSeries ℝ X (X →L[ℝ] E)} {J : X →L[ℝ] E}

theorem constant {c : ℝ → E} {b : ℕ → E} (hc : AnalyticAt ℝ c 0) (hb : Expands c b) :
    b 0 = c 0 := by
  obtain ⟨q, hq⟩ := hc
  rw [hb.unique (expands_coeff hq) .rfl]
  exact hq.coeff_zero _

theorem table_limit (c : Coordinates l w P raw u φ Y g) (hr : BoundedCoeff l raw)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ s in l, 0 ≤ w s) (ha : a 0 = 0)
    {b : ℕ → V} {d : ℕ → X}
    (hu : Agrees l m (pull u (fun _ => a)) d) (hz : ∀ i < m, d i = 0)
    (ht : ∀ i < m, Tendsto (fun s => pull raw (fun _ => a) s i) l (𝓝 (b i))) :
    ∀ i < m, Tendsto (fun s => pull Y (fun j => (φ j).comp a) s i) l (𝓝 (b i)) := by
  intro i hi
  have he := pull_zero c.correction hw hn (bounded_fixed a) (fun _ => ha)
    (bounded_sub (bounded_comp c.column c.table) hr) c.letter (m := i)
    (fun j hj => by simpa only [hz j (hj.trans_lt hi)] using hu j (hj.trans hi.le))
  simp only [pull_sub] at he
  simpa only [sub_add_cancel, zero_add, pull, comp_assoc] using he.add (ht i hi)

theorem secant (hA : BoundedCoeff l A)
    (h₀ : Tendsto (fun s => origin (A s)) l (𝓝 J))
    (a : FormalMultilinearSeries ℝ ℝ X) (m : ℕ) :
    Multiplier l m (pull A (fun _ => a)) J := by
  refine ⟨?_, fun i _ _ => bounded_pull (bounded_fixed a) hA i⟩
  simpa only [pull, coeff, comp_coeff_zero', origin] using h₀

theorem projected (c : Coordinates l w P raw u φ Y g)
    (ha : a 0 = 0) (s : σ) :
    euler ((φ s).comp a).coeff =
      P ∘ euler (pull Y (fun j => (φ j).comp a) s) := by
  simpa only [pull, comp_assoc] using projection P (c.project s) ha

/-- Physical input on finite stationary arcs. For the raw table only
degrees strictly below the order of the force are required. -/
def Limits (l : Filter σ) (Z : X → V) (f : X → X) (raw : σ → FormalMultilinearSeries ℝ X V)
    (u : σ → FormalMultilinearSeries ℝ X X) : Prop :=
  ∀ a : ℝ → X, ∀ v, HasFPowerSeriesAt a v 0 → a 0 = 0 →
    ∀ b, Expands (f ∘ a) b → ∀ m, (∀ i < m, b i = 0) → b m ≠ 0 →
    Agrees l m (pull u (fun _ => v)) b ∧
    ∃ t, Expands (Z ∘ a) t ∧ ∀ i < m,
      Tendsto (fun s => pull raw (fun _ => v) s i) l (𝓝 (t i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction
end
