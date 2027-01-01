module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Integral


/-! Combine one moving insertion with one much smaller magnetic leg at the origin. The charge restores the original unit before the exterior is tested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact

open Network Network.Flow MeasureTheory Set Filter
open Flow.Slot (Mass point scale Room)
open Placement (Layout)
open Critical (Spacing)
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {q u v γ : ℝ} {η : Wide} {k : ℕ}
    {S : Set (Point 2)}


open Module
open Selection.Return.Local.Response
open Power (shift)
open Word (Rule Data Charged Recognizes attach leg)
open Mark.Book (Remote)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)} {D : Data n}
    {P₀ : Probes n F q} {P₁ : Probes n F u} {d : Jet ℂ n}
    {X : Values n (Mass F q)}
    (a : Aperture F q v u k)
    (h₀ : Room F q η γ) (b₀ : Flow.Slot.Placement F q)
    (h : Room F u η γ) (b : Flow.Slot.Placement F u)
    (p : Full.Chart η P₀ P) (p' : Full.Chart η P₁ P)
    (r : Rule F P H D) (hd : Charged F P D d) (hv : Recognizes P₀ D X)
    {O : Family} (ho : Exterior F u O) (hp : Plain O)

theorem pair_shift {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : Values n (X →L[ℝ] ℝ)) (d : Jet ℂ n) (k : ℕ) (x : Values n X) :
    pair T ((shift d ^ k) x) = d^k * pair T x := by
  simp only [pair,Power.evaluate_pow,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

def cone (hs : Ring F v S) (i : Fin 2) (X : Values n (Mass F q)) :=
  (a.gap_window hs).window.column η h₀.fit.one h₀.upper X
    (fun _ => Power.pure 1 (point η (h₀.centerLeg b₀ i)))

def restored (hs : Ring F v S) (i : Fin 2) (d : Jet ℂ n) (X : Values n (Mass F q)) :=
  (shift d ^ k) (cone a h₀ b₀ hs i X)

theorem cone_output (hs : Ring F v S) (i : Fin 2) :
    Word.output (fun _ => h₀.centerLeg b₀ i) (a.gap_window hs).window = leg F k i := by
  rw [Word.output,Local.Point.stack_one]
  exact Word.place_leg i _ _

include p p' r hv ho hp in
theorem read_cone (hs : Ring F v S) (i : Fin 2) :
    IntegrableOn (D.density (Flow.join O (leg F k i))) S ∧
      pair (P₁ O) (cone a h₀ b₀ hs i X) = ∫ y in S, D.density (Flow.join O (leg F k i)) y := by
  have hx : Word.Simple (fun _ : Fin 1 => h₀.centerLeg b₀ i) := fun _ _ => rfl
  have he := Word.integrate p p' r h₀.fit.one h₀.upper _ ho (a.gap_window hs).window
    hv a.positive hp hx (a.clearance hs) rfl
  rw [cone_output a h₀ b₀ hs i] at he
  exact he

include p p' r hv ho hp hd in
theorem read_restored (hs : Ring F v S) (i : Fin 2) :
    IntegrableOn (D.density (attach O i F.ends.unit)) S ∧
      pair (P₁ O) (restored a h₀ b₀ hs i d X) =
        ∫ y in S, D.density (attach O i F.ends.unit) y := by
  obtain ⟨hi,he⟩ := read_cone a h₀ b₀ p p' r hv ho hp hs i
  let T := Insertion.times (d^k)
  have ht : D.density (attach O i F.ends.unit) =
      T ∘ D.density (Flow.join O (leg F k i)) := funext fun y => (hd.density O i k y).symm
  rw [ht,restored,pair_shift,he]
  exact ⟨T.integrable_comp hi,(T.integral_comp_comm hi).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact
end
