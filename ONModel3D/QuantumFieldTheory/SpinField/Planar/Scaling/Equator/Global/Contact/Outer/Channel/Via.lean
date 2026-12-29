module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Chain

/-! Keep the two intermediate record dimensions fixed while changing
the input and output resolutions or applying a local restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix

variable {A B C D E F I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [Fintype F] [Fintype I] [Fintype J]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [DecidableEq E] [DecidableEq F] [DecidableEq I] [DecidableEq J]
    {ρ : Matrix (A × B) (A × B) ℝ} {σ : Matrix (C × D) (C × D) ℝ}
    {δ ε : ℝ}

variable (I J) in
def Via (δ : ℝ) (ρ : Matrix (A × B) (A × B) ℝ) (σ : Matrix (C × D) (C × D) ℝ) : Prop :=
  ∃ (ea : Channel C I) (eb : Channel D J) (da : Channel I A) (db : Channel J B),
    Close δ ρ ((da.tensor db).map ((ea.tensor eb).map σ))

theorem Via.mono (h : Via I J δ ρ σ) (he : δ ≤ ε) : Via I J ε ρ σ := by
  obtain ⟨a,b,c,d,h⟩ := h
  exact ⟨a,b,c,d,h.mono he⟩

theorem Via.fin (h : Via I J δ ρ σ) :
    Via (Fin (Fintype.card I)) (Fin (Fintype.card J)) δ ρ σ := by
  obtain ⟨a,b,c,d,h⟩ := h
  exact finite_record a b c d h

theorem Via.input (h : Via I J δ ρ σ) {τ : Matrix (C × D) (C × D) ℝ}
    (he : 0 ≤ ε) (ht : Close ε σ τ) : Via I J (δ + ε) ρ τ := by
  obtain ⟨a,b,c,d,h⟩ := h
  exact ⟨a,b,c,d,h.trans ((ht.map he (a.tensor b)).map he (c.tensor d))⟩

theorem Via.output (h : Via I J δ ρ σ) {τ : Matrix (A × B) (A × B) ℝ}
    (ht : Close ε τ ρ) : Via I J (ε + δ) τ σ := by
  obtain ⟨a,b,c,d,h⟩ := h
  exact ⟨a,b,c,d,ht.trans h⟩

theorem Via.pre {τ : Matrix (E × F) (E × F) ℝ} (a : Channel E C) (b : Channel F D)
    (h : Via I J δ ρ ((a.tensor b).map τ)) : Via I J δ ρ τ := by
  obtain ⟨c,d,e,f,h⟩ := h
  refine ⟨c.comp a, d.comp b, e, f, ?_⟩
  rwa [map_tensor_comp]

theorem Via.post (h : Via I J δ ρ σ) (hd : 0 ≤ δ) (c : Channel A E) (d : Channel B F) :
    Via I J δ ((c.tensor d).map ρ) σ := by
  obtain ⟨a,b,e,f,h⟩ := h
  refine ⟨a,b,c.comp e,d.comp f,?_⟩
  rw [map_tensor_comp]
  exact h.map hd _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
