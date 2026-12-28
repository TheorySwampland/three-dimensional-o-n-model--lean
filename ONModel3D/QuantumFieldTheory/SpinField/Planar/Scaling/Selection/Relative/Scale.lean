module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scale.Field

/-! Analytic observation growth from the unnormalized measurements.
One field and one coordinate family suffice for each scalar readout.
The estimate uses the same base-point majorants as the actual chart.
The normalized tensors, all state derivatives and the order-independent
loss constants are constructed here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Strip

open Terminal Chart Selection.Scale Set

variable {ι α : Type} {T : ℝ → Type}
    [∀ a, NormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
    {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def measured (o : ∀ a, T a) (J : G ≃L[ℝ] E) (P : ∀ a, T a → G →L[ℝ] E)
    (Y : ∀ b a, T a → G →L[ℝ] T b) (e : ι → E) (g : T 1 → ℂ) (n : ℕ) (w : Fin n → ι) : ℂ :=
  expand (state (directions o (response J P Y) e) 1) n w (tensor g (o 1))

/-- Physical directional data for one scalar observation, before
rescaling the controlled field by the inverse coordinate. -/
def Trace (O : Observation ι α) (z : α) : Prop :=
  ∃ (T : ℝ → Type) (_ : ∀ a, NormedAddCommGroup (T a)) (_ : ∀ a, NormedSpace ℝ (T a))
    (_ : ∀ a, CompleteSpace (T a)) (G E : Type)
    (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G) (_ : CompleteSpace G)
    (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (o : ∀ a, T a) (J : G ≃L[ℝ] E) (e : ι → E) (R : ∀ a b, T a →L[ℝ] T b)
    (P : ∀ a, T a → G →L[ℝ] E) (Y : ∀ b a, T a → G →L[ℝ] T b)
    (ρ K : ℝ) (g : T 1 → ℂ), 0 < ρ ∧
    (∀ a ∈ Ioc (0:ℝ) 1, Majorant (P a) (o a) ρ K ∧ P a (o a) = J.toContinuousLinearMap) ∧
    (∀ b ∈ Ioc (0:ℝ) 1, ∀ a ∈ Ioo 0 b,
      Majorant (Y b a) (o a) ρ (K/(b-a)) ∧ ‖Y b a (o a)‖ ≤ K/(b-a)) ∧
    Restricts o R P Y ∧ AnalyticAt ℝ g (o 1) ∧
    ∀ n (w : Fin n → ι), O.seed ((List.ofFn w).foldl O.shift z) = measured o J P Y e g n w

theorem one_loss [Fintype ι] {O : Observation ι α} (h : ∀ z, Trace O z) : Scale.OneLoss O := by
  intro z
  obtain ⟨T,_,_,_,G,E,_,_,_,_,_,o,J,e,R,P,Y,ρ,K,g,hρ,hp,hy,hr,hg,hs⟩ := h z
  obtain ⟨L,M,hL,hM,hu⟩ := control o J P Y hρ hp hy
  obtain ⟨p,A,B,hA,hB,hg',hb⟩ := series hg
  let D := max L A
  have hD : 0 < D := hL.trans_le (le_max_left _ _)
  have ht := (of_series hg' hb).increase (zero_le_one.trans hA) hB.le (le_max_right L A) le_rfl
  have hw (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
      Geometric (response J P Y b a) (o a) D (M/(b-a)) :=
    (hu a b ha hab hb).increase hL.le (div_pos hM (sub_pos.mpr hab)).le (le_max_left _ _) le_rfl
  obtain ⟨C,hC,hv⟩ := directions_bound hM e hw
  have hc := hr.compatible J e fun a b ha hab hb => (hu a b ha hab hb).analytic
  exact ⟨T,inferInstance,state (directions o (response J P Y) e),
    directions o (response J P Y) e,tensor g (o 1),D,C,B,hD,hC,hB,hv,hc.expand,ht.tensor_bound,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Strip
end
