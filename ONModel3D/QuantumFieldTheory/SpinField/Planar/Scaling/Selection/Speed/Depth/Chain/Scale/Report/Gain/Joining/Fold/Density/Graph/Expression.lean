module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exact

/-! Use one box for every ordinary record. Linearity transports the common spatial sum through all inverse and ordinary slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph

open Filter Finset Real WordJet PowerSeries
open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable Margin)
open Contact (Words Initial Controlled Valid Realization fill wall form code)
open scoped Classical Topology

variable {κ α β : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {L j k s : ℕ} {H K M ε δ c K' : ℝ}
    {r : Realization b t} {f g : Words t → Direction}
open Critical Reference
open Meet (window depth PositiveScale)
open Meet.Weight (Room)
open Density.Transfer (extent)
variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {x y : X}
    {l : Filter ℕ} {w P : ℕ → ℝ} {N : ℕ → ℕ} {R : ℕ → F.Tone → ℝ}
    {U : ℤ → Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}
    {T : ℕ → List Signal.Mark → Profile.Panel A}
    {b₀ D n : ℕ} {C₀ C₁ : ℝ}
local notation "p₀" => Profile.sample T U
local notation "p₁" => Contact.probe b p₀
local notation "G" => Short.read b.unit b.base b.left b.right p₀

def residual (U : ℤ → Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (T : ℕ → List Signal.Mark → Profile.Panel A)
    (b : Book κ) (s j : ℕ) (t : F.Tone) (x y : X) (n : ℕ) (u : Words t) :=
  pulse (T j (Contact.marks b t j u)) (Profile.test U s (-(j:ℤ))) x
    (Density.error U s j (V s j) x y (box n))

omit [Fintype κ] [DecidableEq κ] in
theorem remainder_eq (u : Words t) :
    tangent (Short.ordinary b.unit p₀ s j t u) x y -
      ∑ d ∈ box n, source U V T b s j t x y d u = residual U V T b s j t x y n u := by
  let Z := T j (Contact.marks b t j u)
  let q := Profile.test U s (-(j:ℤ)) (S := Z.sites)
  change tangent (Z.series q) x y - ∑ d ∈ box n, sheet Z U s j (V s j) x y d =
    pulse Z q x (Density.error U s j (V s j) x y (box n))
  rw [tangent_series Z q (Profile.test_graded U s _),error_eq]
  rw [show (∑ d ∈ box n, sheet Z U s j (V s j) x y d) =
      pulse Z q x (fun f => ∑ c ∈ box n, hole U s j (V s j) x y c f) from
    (pulse_sum Z q x (box n) (hole U s j (V s j) x y)).symm]
  rw [← pulse_sub Z q x (fun f => tangent (q f) x y)
      (fun f => ∑ c ∈ box n, hole U s j (V s j) x y c f)]
  rfl

set_option maxHeartbeats 1200000 in
theorem difference (hw : (b.scheme (form t)).Bounded L H) (hK : 1 ≤ K)
    (hd : 0 ≤ δ) (hfee : δ*Cut.Wall.feeAt κ L H K ≤ 1)
    (hi : Initial b t ε j r (p₁ s j t 0) K δ) (hv : Valid b t ε j) (i : ℕ) :
    fderiv ℝ (fun z => coeff (i+1) (G s j t z)) x y -
      ∑ d ∈ box n, coeff i (site U V T b s j t x y d) =
      coeff i (differential b t (p₁ s j t x) (residual U V T b s j t x y n)) := by
  rw [← tangent_coeff,tangent_read (Profile.sample_graded T U) hw hK hd hfee hi hv]
  unfold site
  rw [← map_sum,← map_sum,← map_sub,← map_sub]
  refine congrArg (coeff i) (congrArg (differential b t (p₁ s j t x)) ?_)
  funext u
  rw [Pi.sub_apply,Finset.sum_apply]
  exact remainder_eq u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
