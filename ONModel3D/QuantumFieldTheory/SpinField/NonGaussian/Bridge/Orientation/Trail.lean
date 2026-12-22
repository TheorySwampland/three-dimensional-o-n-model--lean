module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Joint

/-! The open trail in the alpha layer of `ising-i/trace.md` and
`switch/background.md`. At each arrival, pair its positive half-edge
uniformly with one of the negative half-edges. There are half as many
choices as the degree including the two external labels. An internal
departure fixes one fair direction, whereas a terminating pairing does
not. Hence their respective coefficients one and two below. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation

open StatisticalMechanics.PhaseDiagram XY

variable {I : Type} [DecidableEq I]

theorem slots_pos (l : List (I × I)) (a b : I) :
    0 < degree a l + 1 + leg a b :=
  add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (degree_nonneg a l) zero_lt_one)
    (leg_nonneg a b)

theorem depart_congr_length {f g : I → List (I × I) → ℝ} (a : I) (l : List (I × I))
    (hf : ∀ x w, w.length + 1 = l.length → f x w = g x w) :
    depart a l f = depart a l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    rw [depart,depart,hf v l rfl,hf u l rfl]
    congr 1
    apply ih
    intro x w hw
    exact hf x _ (congrArg Nat.succ hw)

theorem depart_congr {f g : I → List (I × I) → ℝ} (a : I) (l : List (I × I))
    (hf : ∀ x w, w.length < l.length → f x w = g x w) :
    depart a l f = depart a l g :=
  depart_congr_length a l fun x w hw => hf x w (Nat.lt_of_succ_le hw.le)

def drawAux : ℕ → List (I × I) → I → I → (List I → List (I × I) → ℝ) → ℝ
  | 0,_,_,_,_ => 0
  | n+1,l,a,b,F =>
    (2 * leg a b * F [a] l +
      depart a l (fun x w => drawAux n w x b (fun t s => F (a::t) s))) /
        (degree a l + 1 + leg a b)

/-- Integrate a test of the ordered vertex sequence, including its ends,
and the unused list of numbered bonds. Each departure removes one copy.
The test is responsible for weighting the unused bonds. -/
def draw (l : List (I × I)) (a b : I) (F : List I → List (I × I) → ℝ) : ℝ :=
  drawAux (l.length + 1) l a b F

theorem draw_step (l : List (I × I)) (a b : I) (F : List I → List (I × I) → ℝ) :
    (degree a l + 1 + leg a b) * draw l a b F =
      2 * leg a b * F [a] l + depart a l (fun x w => draw w x b (fun t s => F (a::t) s)) := by
  rw [draw,drawAux,mul_div_cancel₀ _ (slots_pos l a b).ne']
  congr 1
  apply depart_congr_length
  intro x w hw
  unfold draw
  rw [hw]

variable [Fintype I]

/-- Unused bonds form the alpha vacuum. Even if the two labels coincide,
the arrival may continue along an internal bond. -/
def trail (l : List (I × I)) (a b : I) (f : List I → ℝ) : ℝ :=
  draw l a b (fun t s => orient s 1 * f t)

theorem trail_step (l : List (I × I)) (a b : I) (f : List I → ℝ) :
    (degree a l + 1 + leg a b) * trail l a b f =
      2 * leg a b * orient l 1 * f [a] +
        depart a l (fun x w => trail w x b (fun t => f (a::t))) := by
  rw [trail,draw_step,mul_assoc (2 * (leg a b : ℝ)) (orient l 1)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation
end
