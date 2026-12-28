module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Affine

/-! # Independence of the two perturbations

All private coefficients are shifted at once. On a cell assigned to
one side, the windows selected on the other side have zero slope,
so the same true reading is obtained by shifting only that side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal


open Scaling.Equator.Window

namespace Band

variable {I : Type} {N : Nets} {r L n : ℕ} {ω : Nets.Sample} {b e : Bool}
    {c v z : Site} {j : I → Nets.Label} {A : Finset I}

def cells (N : Nets) (ω : Nets.Sample) (b : Bool) (c : Site) (L : ℕ)
    (v : Site) (n : ℕ) : Fin (n+n) → Finset Site :=
  Fin.append (m := n) (n := n) (group N ω b c L v false) (group N ω b c L v true)

def pairGroups (N : Nets) (ω : Nets.Sample) (b : Bool) (c : Site) (L : ℕ)
    (v : Site) (w : Point 2) (n : ℕ) : Fin (n+n) → Finset Site :=
  Fin.append (m := n) (n := n) (groups N ω b c L v w false) (groups N ω b c L v w true)

theorem map_cells (N : Nets) (ω : Nets.Sample) (b : Bool)
    (c : Site) (L : ℕ) (v : Site) (w : Point 2) (n : ℕ) :
    (List.ofFn (cells N ω b c L v n)).map (selected N.k N.D w) =
      List.ofFn (pairGroups N ω b c L v w n) := by
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  cases i using Fin.addCases <;>
    simp only [Function.comp_apply,cells,pairGroups,Fin.append_left,Fin.append_right,groups]

theorem incident (p : Panel N r ω b j A c L v) (h : Space N b L n) :
    incidentGroups N r ω b c L v (List.ofFn (cells N ω b c L v n)) := by
  intro U hU
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hU
  cases i using Fin.addCases <;>
    simp only [cells,Fin.append_left,Fin.append_right] <;>
    exact ⟨group_nonempty N ω b c v h.large _ _,fun _ hx => group_touches p hx⟩

theorem pairwise (h : Space N b L n) (ω : Nets.Sample) (c v : Site) (w : Point 2) :
    Pairwise fun i l =>
      Disjoint (pairGroups N ω b c L v w n i) (pairGroups N ω b c L v w n l) := by
  intro i l hne
  cases i using Fin.addCases <;> cases l using Fin.addCases <;>
    simp only [pairGroups,Fin.append_left,Fin.append_right] <;>
    apply groups_disjoint h
  · exact fun he => hne (congrArg _ he.2)
  · simp
  · simp
  · exact fun he => hne (congrArg _ he.2)

def takeSide (e : Bool) (u t : Fin n → ℝ) : Fin n → ℝ := if e then t else u

theorem observe_pair (S T : Fin n → Finset Site) (a : Coefficient) (u t : Fin n → ℝ)
    (x : Point 2) :
    Height.Minimum.observe (shifted (Fin.append S T) a (Fin.append u t)) x =
      Height.Minimum.observe a x + ((∑ i, u i * Height.Minimum.slope (S i) x) +
        ∑ i, t i * Height.Minimum.slope (T i) x) := by
  rw [observe_shifted,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem profile_equal (h : Space N b L n) (ω : Nets.Sample) (w : Point 2)
    (a : Coefficient) (u t : Fin n → ℝ)
    (hz : ∀ i : Fin n, ¬main (center c L v) (width L) (!e) i z) :
    profile N w (shifted (pairGroups N ω b c L v w n) a (Fin.append u t))
      (nearestSite N ω b z) =
    profile N w (shifted (groups N ω b c L v w e) a (takeSide e u t))
      (nearestSite N ω b z) := by
  have hh (i : Fin n) := groups_fixed h ω w (hz i)
  rw [profile,pairGroups,observe_pair,profile,observe_shifted]
  cases e <;> simp only [Bool.not_false,Bool.not_true] at hh <;>
    simp only [takeSide,hh,mul_zero,Finset.sum_const_zero,add_zero,zero_add,
      Bool.false_eq_true,ite_false,ite_true]

theorem owner_equal (h : Space N b L n) (ν : Grid.Law) (w : Point 2)
    (a : Coefficient) (u t : Fin n → ℝ) {q : I}
    (hz : z ∈ box r) (hq : q ∈ owners N ω j (rows N ω c L v j A e) z) :
    precision N ν ω b
      (profile N w (shifted (pairGroups N ω b c L v w n) a (Fin.append u t))) (j q) =
    precision N ν ω b
      (profile N w (shifted (groups N ω b c L v w e) a (takeSide e u t))) (j q) := by
  unfold precision Nets.varying
  split
  · rename_i hcol
    obtain ⟨hi,he⟩ := mem_owners.mp hq
    rw [hcol] at he
    rw [← he,profile_equal (e := e) h ω w a u t
      (fun _ => rows_fixed h hi (owner_mem hq hz))]
  rfl

theorem read_of_weight {Y Z : Ramp.Panel} (hs : Y.support = Z.support)
    (he : ∀ z ∈ Y.support, Y.weight z = Z.weight z) : Y.read = Z.read := by
  rw [Ramp.Panel.read,Ramp.Panel.read,← hs]
  refine Finset.image_congr fun z hz => ?_
  exact congrArg (fun t : ℝ => (Sum.inr (z,t) : Ramp.Label)) (he z hz)

theorem white_read_equal (N : Nets) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample)
    (b : Bool) (j : I → Nets.Label) (A : Finset I) (X : ℝ) (x y : Profile)
    (h : ∀ z ∈ box r, ∀ q ∈ owners N ω j A z,
      precision N ν ω b x (j q) = precision N ν ω b y (j q)) :
    (whitePanel N ν r ω b j A X x).read = (whitePanel N ν r ω b j A X y).read := by
  refine read_of_weight (Y := whitePanel N ν r ω b j A X x)
    (Z := whitePanel N ν r ω b j A X y) rfl fun z hz => ?_
  exact congrArg (X * ·) (Finset.sum_congr rfl fun q hq => h z (mem_white.mp hz).1 q hq)

theorem read_equal (h : Space N b L n) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample)
    (j : I → Nets.Label) (A : Finset I) (c v : Site) (X : ℝ) (w : Point 2)
    (a : Coefficient) (e : Bool) (u t : Fin n → ℝ) :
    (whitePanel N ν r ω b j (rows N ω c L v j A e) X
      (profile N w (shifted (pairGroups N ω b c L v w n) a (Fin.append u t)))).read =
    (whitePanel N ν r ω b j (rows N ω c L v j A e) X
      (profile N w (shifted (groups N ω b c L v w e) a (takeSide e u t)))).read := by
  refine white_read_equal N ν r ω b j _ X _ _ ?_
  exact fun _ hz _ hq => owner_equal h ν w a u t hz hq

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
