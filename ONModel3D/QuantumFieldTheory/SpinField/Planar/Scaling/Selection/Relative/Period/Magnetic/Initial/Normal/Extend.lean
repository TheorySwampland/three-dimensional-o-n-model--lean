module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Real

/-! Extend the real projected replacement identity to arbitrary
normal local measures. Testing one input color at a time requires
only a single atom at a prescribed site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Normal

open Network Network.Flow Finset
open Slot (Mass Local Room point readAt pairing)
open Mark (Atom)
open Mark.Orbit (project)
open Initial.Window (shrink)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide}
    (h : Room F u η γ) (p : Slot.Placement F u) (o : F.Tables)
local notation "W" => Mass F u
local notation "x₀" => F.slice o η.width
local notation "basePoint" => (fun _ : Empty → ℝ => x₀)

def unit (j : Fin 2) (w : Local F u) (i : Fin 2) : Atom Empty F u where
  n := 1
  label _ := w
  weight _ _ := if i = j then 1 else 0
  analytic _ := analyticAt_const

theorem input (η : Wide) (j : Fin 2) (w : Local F u) :
    (fun i => (unit j w i).input η 0) = Pi.single j (point η w) := by
  funext i
  by_cases hi : i = j
  · subst i
    rw [Pi.single_eq_same,Atom.input]
    change (∑ _ : Fin 1, (if j = j then (1:ℝ) else 0) • point η w) = _
    rw [Fin.sum_univ_one,ite_eq_left rfl,one_smul]
  simp [unit,Atom.input,hi]

theorem atomic (a : Atom Empty F u) (O : Family) (n : ℕ) :
    pairing h.fit.one h.upper η O o x₀ (shrink h n (a.input η 0)) =
      a.shrunken o η basePoint O n 0 := by
  simp only [Atom.input,map_sum,map_smul,smul_eq_mul,Window.shrink_point,Slot.pairing_point]
  rfl

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

def Atoms (k : ℕ) : Prop :=
  ∀ (O : Family), Mark.Book.Remote F O → ∀ (I : Fin 2 → Atom Empty F u) (c : Fin 2) (n : ℕ),
    (Atom.orbit I c).shrunken o η basePoint O n 0 =
      Mark.observe h o basePoint O 0
        (h.replacement p o k n c x₀ (project (fun i => (I i).input η 0)))

def Replaces (k : ℕ) : Prop :=
  ∀ (O : Family), Mark.Book.Remote F O → ∀ (X : Fin 2 → W), project X = X →
    ∀ (c : Fin 2) (n : ℕ),
      pairing h.fit.one h.upper η O o x₀ (shrink h n (X c)) =
        pairing h.fit.one h.upper η O o x₀ (h.replacement p o k n c x₀ X)

variable {h p o} {k : ℕ}

theorem Atoms.extension (ha : Atoms h p o k) : Replaces h p o k := by
  intro O hO X hX c n
  let L := readAt h.fit.one h.upper η O o x₀
  let H := pairing h.fit.one h.upper η O o x₀
  let A := (H.comp (shrink h n)).comp ((ContinuousLinearMap.proj c).comp project)
  let B := (H.comp (h.replacement p o k n c x₀)).comp project
  have he (j : Fin 2) : (fun M : W => A (Pi.single j M)) = (fun M => B (Pi.single j M)) := by
    obtain ⟨V,hV⟩ := Window.shrink_tested h n L
    have hA : Tested (fun M : W => A (Pi.single j M)) := by
      obtain ⟨P,hP⟩ := projected j c V
      exact ⟨P,fun M => (hV _).trans (hP M)⟩
    have hB : Tested (fun M : W => B (Pi.single j M)) :=
      replacement h p o x₀ (fun M => project (Pi.single j M)) (projected j) k n c L
    refine hA.ext_point η hB (fun w => ?_)
    have ho := ha O hO (unit j w) c n
    rw [← atomic h o] at ho
    rw [← input]
    change H (shrink h n (project _ c)) = _
    rw [Mark.Orbit.project_input]
    exact ho
  have hs : ∑ j, Pi.single j (X j) = X := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have hf : A X = B X := by
    conv_lhs => rw [← hs,map_sum]
    conv_rhs => rw [← hs,map_sum]
    exact sum_congr rfl fun j _ => congrFun (he j) (X j)
  change H (shrink h n (project X c)) = H (h.replacement p o k n c x₀ (project X)) at hf
  rw [hX] at hf
  exact hf

open Mark (Space Book Agrees Similar Keeps Balanced Dilates moment view phi Center)
open Slot (SpectralWindow factor dimension)
open Mobius.Table (Kit)
variable {Δ : ℝ} {τ : Tuning κ} {K : Critical.Interaction.Kernel 2}
    {kit : Kit κ} {L : Space ℝ →ₗ[ℝ] ℝ} {b : Book κ}
    {f : (κ → ℝ) →L[ℝ] Stress.Insertion.Radial.Space (Stress.magneticExtension K) Δ}
    {g : Stress.Insertion.Radial.Space (Stress.magneticExtension K) Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}

theorem actual (h : Room F u η γ) (p : Slot.Placement F u)
    (s : SpectralWindow o η Δ γ)
    (ha : Realization F τ K Δ kit f g D) (hd : (g.comp f).comp D = 1)
    (ho : Steady F.cost F.period_pos o (reference K Δ kit F.protect F.ratio.val))
    (he : F.ends = b.ends) (hL : Agrees L K Δ) (hs : Similar L)
    (hi : Mark.Orbit.Invariant b ℝ) (hg : ∀ a, Keeps L a)
    (hb : Balanced L) {r : ℝ} (hdil : Dilates (moment L) F.ratio r)
    (t : Short.Leading (moment L) F.ratio γ (factor o η x₀)⁻¹)
    (hk : 0 < k)
    (hn : ∀ i j, (factor o η x₀)^(2*k) *
      view L (Room.far F k i) (phi ℝ j) = if i = j then 1 else 0)
    (hc : Center L F.ends.unit (F.ends.unit.val ^ (-dimension o η x₀))) :
    Replaces h p o k :=
  Atoms.extension fun _ hO => Mark.Book.real_orbit h p s ha hd ho he hL hs hi hg hb hdil
    t hk hn hc hO

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Normal
end
