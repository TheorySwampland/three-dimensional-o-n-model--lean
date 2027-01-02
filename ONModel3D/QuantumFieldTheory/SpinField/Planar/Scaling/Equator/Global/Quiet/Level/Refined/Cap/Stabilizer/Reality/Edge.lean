module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Reality.Measurement

/-! Time reflection preserves the entire set of admissible numerical series. The limiting edge value is consequently independent of the time orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Reality

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open Read.Mix (direction norm_direction)
open scoped Topology ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y : H} {P Q R : VonNeumannAlgebra H} {M : Set ℂ → VonNeumannAlgebra H}
    {C : Conjugation H} {c : ℂ} {b i o u a : ℝ} {step : ℕ → ℝ}

variable {E T : Set ℂ} {v : ℕ → ℝ}

theorem series (hf : C.act Ω = Ω) (h : Preserves C M)
    (hw : Window.Series M x Ω u step E T v) : Window.Series M (C.act x) Ω u step E T v := by
  filter_upwards [hw] with n hn
  obtain ⟨ι,h₁,h₂,D,f,hm,he⟩ := hn
  exact ⟨ι,h₁,h₂,D,f,measurement hf h hm,he⟩

theorem edge (hf : C.act Ω = Ω) (h : Preserves C M) (x : H) :
    Window.edge M (C.act x) Ω u step E T = Window.edge M x Ω u step E T := by
  have he : Window.Series M (C.act x) Ω u step E T = Window.Series M x Ω u step E T := by
    funext v
    refine propext ⟨fun hw => ?_,series hf h⟩
    simpa only [C.twice] using series hf h hw
  classical
  exact congrArg (fun Z : (ℕ → ℝ) → Prop =>
    if h : ∃ l, ∃ v, Z v ∧ Tendsto v atTop (𝓝 l) then h.choose else 0) he

omit [CompleteSpace H] in
theorem ray (hf : C.act Ω = Ω) (x : H) :
    Local.ray Ω (C.act x) = C.act (Local.ray Ω x) := by
  by_cases hx : x = 0
  · simp [Local.ray,hx,hf]
  have he := norm_ne_zero_iff.mp ((C.act.norm_map x).trans_ne (norm_ne_zero_iff.mpr hx))
  rw [Local.ray,Local.ray,ite_eq_right hx,ite_eq_right he,normalized]

theorem mass (hf : C.act Ω = Ω) (h : Preserves C M) (x : H) :
    Window.mass M Ω u step E T (C.act x) = Window.mass M Ω u step E T x := by
  rw [Window.mass,Window.mass,C.act.norm_map,ray hf,edge hf h]

theorem inner (hf : C.act Ω = Ω) (h : Preserves C M) (x : H) :
    Window.innerForm M Ω u step c b i o (C.act x) = Window.innerForm M Ω u step c b i o x := by
  change Window.front M (C.act x) Ω c b i o + _ = Window.front M x Ω c b i o + _
  rw [front hf h,mass hf h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Reality
end
