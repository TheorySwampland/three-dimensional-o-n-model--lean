module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Assembly.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Source
import Mathlib.Tactic.Positivity

/-! A single countable list of regions serves every clipping
exponent, every angular step and every subdivision depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Assembly

open Set

def Registered (t : ℝ × ℝ → ℝ) :=
  ∀ (n : ℕ) (e : Bool) (k j m : ℕ),
    let h := step n e
    let β := scale h j
    let w := Fan.width m β
    Valid h k j w → ∀ F A, 0 ≤ A → Clip.Fund F t cost β w (clearance j) A → Charge h k j F A

theorem register (hn : Nodes) (he : Endpoints) (ha : Hinges) :
    Requires Registered := by
  unfold Registered
  refine Requires.all fun n => Requires.all fun e => Requires.all fun k =>
    Requires.all fun j => Requires.all fun m => ?_
  dsimp only
  exact Requires.imp fun hv => quotation hn he ha hv

theorem Registered.rate {t : ℝ × ℝ → ℝ} {F : Readout} (ht : Registered t)
    (hp : Clip.Available F t cost) : Rate F := by
  intro ν hν
  obtain ⟨μ,hμ,m,hm,h₁,h₂,D,hD,σ,hσ,ε,hε,h⟩ := hp ν hν
  refine ⟨μ,hμ,m,hm,h₁,h₂,D,hD,σ,hσ,min (1/1000) ε,lt_min (by norm_num) hε,?_⟩
  intro n e k j
  dsimp only
  intro hs hk hj hw hl
  have hb : scale (step n e) j ∈ Ioc 0 ε :=
    ⟨div_pos hs.1 (by positivity),(div_le_self hs.1.le (one_le_pow₀ (by norm_num))).trans
      (le_min_iff.mp hs.2).2⟩
  have he := hb.1
  exact ht n e k j m ⟨⟨hs.1,(le_min_iff.mp hs.2).1⟩,hk,hj,hw⟩ _ _
    (mul_nonneg hD.le (Real.rpow_pos_of_pos he _).le) (h _ hb _ hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Assembly
end
