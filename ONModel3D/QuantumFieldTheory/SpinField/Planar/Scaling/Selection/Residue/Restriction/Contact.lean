module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Contact

/-! Assemble finite stationary contact from the two moving differential
equations. After contracting with arc velocity, both ideal corrections
already tend to zero through every order used in contact. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction

open Filter Meet Selection.Path FormalMultilinearSeries
open scoped Topology

variable {σ X E U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  {l : Filter σ} {w : σ → ℝ} {m : ℕ}
  {v : σ → FormalMultilinearSeries ℝ ℝ E} {g : σ → FormalMultilinearSeries ℝ E E}
  {Y : σ → FormalMultilinearSeries ℝ E U} {W : σ → FormalMultilinearSeries ℝ E (E →L[ℝ] U)}
  {D : σ → FormalMultilinearSeries ℝ E (E →L[ℝ] E)}
  {P : U →L[ℝ] E} {J : X →L[ℝ] E} {B : Expansion X E U}
  {u : σ → ℕ → X} {S : σ → ℕ → X →L[ℝ] E}

private theorem multiplier_zero : Multiplier l m (fun _ _ => (0 : X →L[ℝ] U)) 0 :=
  ⟨tendsto_const_nhds, fun _ _ _ => ⟨0, eventually_map.mpr (Eventually.of_forall
    fun _ => (norm_zero : ‖(0 : X →L[ℝ] U)‖ = 0).le)⟩⟩

private theorem zero_product (u : ℕ → X) (j : ℕ) :
    coeffApply (fun _ => (0:X →L[ℝ] U)) u j = 0 := by
  simp [coeffApply]

theorem contact [CompleteSpace E] [CompleteSpace U]
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ s in l, 0 ≤ w s)
    (hv : BoundedCoeff l v) (h₀ : ∀ s, v s 0 = 0)
    (hY : BoundedCoeff l Y) (hg : BoundedCoeff l g)
    (hW : BoundedCoeff l W) (hD : BoundedCoeff l D)
    (he : Multiple l w (fun s => (Y s).derivSeries - W s) g)
    (he' : Multiple l w (fun s => (g s).derivSeries - D s) g)
    (hπ : ∀ s, euler (v s).coeff = P ∘ euler (pull Y v s))
    (hS : Multiplier l m S J)
    (hb : ∀ i ≤ m, Tendsto (fun s => pull g v s i - coeffApply (S s) (u s) i) l (𝓝 0))
    (hu : Agrees l m u B.f)
    (ht : ∀ i < m, Tendsto (fun s => pull Y v s i) l (𝓝 (B.Y i)))
    (hr : ∀ i < m, Tendsto (fun s => pull W v s i) l (𝓝 (B.W i)))
    (hd : ∀ i < m, Tendsto (fun s => pull D v s i) l (𝓝 (B.D i)))
    (hz : ∀ i < m, B.f i = 0) (hd₀ : B.D 0 = 0) :
    ∃ A, Contact l m P J A B := by
  let A : σ → Sample X E U := fun s =>
    ⟨⟨pull Y v s, u s, pull W v s, pull D v s⟩, S s, fun _ => 0, fun _ => 0⟩
  have hzero (i : ℕ) (hi : i < m) : Tendsto (fun s => pull g v s i) l (𝓝 0) := by
    simpa only [sub_add_cancel, hz _ hi, map_zero, zero_add] using
      (hb _ hi.le).add (hS.product hu hz hi.le)
  refine ⟨A, hz, hu, ht, bounded_pull hv hY m, hr, hd, hd₀, hS,
    multiplier_zero, multiplier_zero, ?_, ?_⟩
  · intro k hk
    have heq := equation he hw hn hv h₀ hY hW hg (m := k)
      (fun i hi => hzero i (hi.trans hk))
    simpa only [A, Expansion.tableError, Expansion.velocity, zero_product, sub_zero, hπ] using heq
  intro k hk
  have heq := equation he' hw hn hv h₀ hg hD hg (m := k)
    (fun i hi => hzero i (hi.trans_le hk))
  have hu' := ((hb k hk).const_smul k)
  simp only [smul_sub, smul_zero] at hu'
  simp only [hπ] at heq
  simpa only [A, Sample.change, Expansion.velocity, zero_product, sub_zero, euler,
    sub_sub_sub_cancel_left] using heq.sub hu'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction
