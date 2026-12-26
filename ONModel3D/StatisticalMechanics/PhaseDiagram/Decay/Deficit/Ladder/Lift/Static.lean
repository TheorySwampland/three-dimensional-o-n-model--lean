module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Cell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Mark

/-! The frozen phase matrix lifted into low observation coordinates. The diagonal and
fixed-time estimates both hold with the first-slot mark. See positive/pinch.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
  (upTo phaseRows keep root phaseCharge)

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {K m d R : ℕ} [NeZero d] (site : Fin K → V) (step : V × Fin m ≃ Fin K)
  (τ : ℕ) (w : Fin K → ℝ) (e : (Fin d → V) ≃ C) (p : C → V)
  (T : Fin m → Matrix V C ℝ) (I : Option (Set V))

/-- The rows of a phase matrix with endpoint weights and a first-slot mark. -/
def phase (I : Option (Set V)) : Matrix (Fin K) (Fin d → Slot V K) ℝ :=
  restrict e (fun x => test I (p x))
    (phaseRows step w τ (deadline site m) (fraction site m) (e ∘ sites) T)

/-- The marked root controlling an entire static sheet. -/
def size (p : C → V) (T : Fin m → Matrix V C ℝ) (I : Option (Set V)) : ℝ :=
  root fun u => norm 4 (Low.keep (fun _ x => test I (p x)) (T u))

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem phase_eq (hp : ∀ x, p (e x) = x 0) :
    phase site step τ w e p T I =
      sheet site m I (fun j x => upTo τ j (w j * T (step.symm j).2 (step.symm j).1 (e x))) := by
  unfold upTo
  rw [sheet_eq site m hp I τ (Y := fun j c => w j * T (step.symm j).2 (step.symm j).1 c)
    (fun _ _ => rfl)]
  simp only [phase,phaseRows,Low.answers,one_mul]

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem marked_phase (hp : ∀ x, p (e x) = x 0)
    (hT : ∀ u y x a, T u y (e (x ∘ Equiv.swap 0 a)) = T u y (e x)) :
    MarkedColumns (phase site step τ w e p T) := by
  simp only [funext (fun I => phase_eq site step τ w e p T I hp)]
  exact marked_sheet site m fun j x a => by rw [hT]

omit [NeZero d] in
theorem norm_phase {l : ℝ} (hl : 0 ≤ l) (hw : ∀ j, w j ^ 2 ≤ l/m) :
    norm 4 (phase site step τ w e p T I) ≤ √2 * √l * size p T I := by
  have he : phase site step τ w e p T I = phaseRows step w τ (deadline site m) (fraction site m)
      (e ∘ sites) (fun u => Low.keep (fun _ y => test I (p y)) (T u)) :=
    Low.keep_phaseRows step w τ (deadline site m) (fraction site m) (e ∘ sites) T
      (fun _ y => test I (p y))
  rw [he]
  exact Low.phaseRows_four step hl hw _ _ _ _ (sum_chart _ _ e) _

omit [NeZero d] in
theorem phase_divided (H : V → Fin (R+1)) (hK : K ≤ m^2) (hm : 0 < m)
    {l γ a b : ℝ} (hl : 0 ≤ l) (hw : ∀ j, w j ^ 2 ≤ l/m) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1/4)
    (ha : 0 ≤ a) (hT : ∀ k : ℕ, 2^k ≤ R+1 →
      phaseCharge T (Cut.faceCell H k) ≤ a * ((2:ℝ)^k)^(-γ))
    (hb : size p T I ≤ b) {M : ℕ} (hM : 0 < M) :
    ∑ t, norm 4 (Insert.within Fin.val (Cut.part K (Cut.refined (Cut.divide step H) K M) t)
      (phase site step τ w e p T I)) ^ 4 ≤ (Cut.staticPrice l a b * (M:ℝ)^(-(γ/2))) ^ 4 :=
  Cut.static_divided step H hK hm hl hw hγ hγ' τ (deadline site m) (fraction site m)
    (e ∘ sites) (sum_chart site m e) T ha hT (fun x => test I (p x)) hb hM

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
