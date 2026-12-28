module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Chart

/-! # Joining independent end charts on the finite sign model -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ} {f g : V → V}
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {i j u v : V} {a b : V → Circle}

variable {P Q : Chart V} {l k : V → ℕ}

def joinMap (S : Finset V) (f g : V → V) (i : V) : V :=
  if i ∈ S then f i else g i

omit [Fintype V] in
theorem join_preserves (hf : ∀ i ∈ S, f i ∈ S) (hg : ∀ i ∈ T, g i ∈ T) :
    ∀ i ∈ S ∪ T, joinMap S f g i ∈ S ∪ T := by
  intro i hi
  by_cases hs : i ∈ S
  · exact Finset.mem_union_left _ (by simpa [joinMap,hs] using hf _ hs)
  have ht := Or.resolve_left (Finset.mem_union.mp hi) hs
  exact Finset.mem_union_right _ (by simpa [joinMap,hs] using hg _ ht)

def Chart.splice (S : Finset V) (P Q : Chart V) : Chart V where
  fst := joinMap S P.fst Q.fst
  snd := joinMap S P.snd Q.snd
  a := fix S P.a Q.a
  b := fix S P.b Q.b
  table := fun r s => fixAngles S (P.table r s) (Q.table r s)
  real r s := by
    funext i
    have hp := congrFun (P.real r s) i
    have hq := congrFun (Q.real r s) i
    by_cases hi : i ∈ S <;> simp [fixAngles,labels,joinMap,fix,hi] at hp hq ⊢
    · exact hp
    exact hq
  imag r s := by
    funext i
    have hp := congrFun (P.imag r s) i
    have hq := congrFun (Q.imag r s) i
    by_cases hi : i ∈ S <;> simp [fixAngles,labels,joinMap,fix,hi] at hp hq ⊢
    · exact hp
    exact hq

def marked (S T : Finset V) (x y : E → V) (J : E → ℝ)
    (P Q : Chart V) (l k : V → ℕ) : ℝ :=
  Orthogonal.pair
    (powers x y (vertical (S ∪ T) (joinMap S P.fst Q.fst)))
    (powers x y (vertical (S ∪ T) (joinMap S P.snd Q.snd)))
    (coupling S T x y J P.a Q.a) (coupling S T x y J P.b Q.b) l k

theorem marked_zero (S T : Finset V) (x y : E → V) (J : E → ℝ) (P Q : Chart V) :
    marked S T x y J P Q 0 0 = reading S T x y J (joinMap S P.fst Q.fst)
      (joinMap S P.snd Q.snd) P.a P.b Q.a Q.b := rfl

theorem marked_eq (x y : E → V) (J : E → ℝ)
    (hp : P.supported S) (hq : Q.supported T)
    (hl : OnPins (S ∪ T) l) (hk : OnPins (S ∪ T) k) :
    marked S T x y J P Q l k = ∑ r, ∑ s, monomial l r * monomial k s *
      joint S T (graphWeight x y J) (P.table r s) (Q.table r s) :=
  (plane_sum x y J (join_preserves hp.1 hq.1) (join_preserves hp.2 hq.2) hl hk
    (Chart.splice S P Q).table (Chart.splice S P Q).real (Chart.splice S P Q).imag).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
