module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.First

/-! Physical coordinates for the passage through the aperture.
Both main insertions are rounded on the original lattice. The
distance from the lower point, and not the unrounded upper
position, is the coordinate used at the start of the passage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter MeasureTheory StatisticalMechanics
open scoped Topology
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Fixed.Construction (boxWord)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Analytic (Widths)
open Analytic.Parallel

variable {ι : Type*} {l : Filter ι} {U : Ultrafilter ι} {N d : ι → ℕ} {x : ι → ℤ}
    {b v u z A B C : ℝ} {p e : ℕ} {X Y W : ι → Reading}
    {T : Fin 3 → ι → Reading} {D : ι → Set Site}

def height (a : ℝ) : Point 2 := a • axis 2

def testAt (N d : ι → ℕ) (x : ι → ℤ) (X Y W : ι → Reading)
    (T : Fin 3 → ι → Reading) (b v u z : ℝ) : Experiment ι where
  N := N
  W := W
  X := X
  Y := Y
  T := T
  x t i := Pi.single 2 (x i + ⌊(u+t)*N i⌋)
  y i := -(Pi.single 2 (d i:ℤ) : Site)
  origin := height (b-v+u)
  fixed := height (-v)
  unit := z

theorem read_testAt (t : ℝ) (i : ι) :
    route N d x X Y W (u+t) i = (testAt N d x X Y W T b v u z).read [] t i := by
  simp only [route,Experiment.read,Analytic.value,boxWord,Experiment.centers,
    Experiment.letters,testAt,positions,probes,Analytic.Parallel.join,List.length_nil,Fin.prod_univ_succ,Fin.cons_zero,
    Fin.cons_succ,Fin.prod_univ_zero,mul_one,vertical,behind_translate]
  rfl

theorem axis_limit (hx : Tendsto (fun i => (x i:ℝ)/N i) l (𝓝 b)) :
    Tendsto (fun i => Analytic.Parallel.scale (N i) (Pi.single 2 (x i))) l (𝓝 (height b)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases hj : j = 2
  · simpa [Analytic.Parallel.scale,height,axis,hj] using hx
  simp [Analytic.Parallel.scale,height,axis,Pi.single_eq_of_ne hj]
  exact tendsto_const_nhds

structure Tube (l : Filter ι) (N : ι → ℕ) (D : ι → Set Site) (b v u z : ℝ) : Prop where
  positive : 0 < z
  small : z ≤ 1
  gap : 100*z ≤ dist (height (b-v+u)) (height (-v))
  outside : ∀ᶠ i in l, ∀ y ∈ D i, 100*z ≤ dist (Analytic.Parallel.scale (N i) y) (height (b-v+u)) ∧
    100*z ≤ dist (Analytic.Parallel.scale (N i) y) (height (-v))

private theorem narrow {L : Filter ι} (h : Widths l N p A X) (hu : L ≤ l) :
    Widths L N p A X := fun s hs hs' => (h s hs hs').filter_mono hu

theorem Tube.fits (h : Tube l N D b v u z)
    (hn : Tendsto N l atTop)
    (hx : Tendsto (fun i => ((x i + (d i:ℤ) : ℤ):ℝ)/N i) l (𝓝 b))
    (hd : Tendsto (fun i => (d i:ℝ)/N i) l (𝓝 v))
    (hX : Widths l N p A X) (hY : Widths l N e B Y) (hT : ∀ j, Widths l N 3 C (T j))
    (hs : ∀ᶠ i in l, DependsOn (W i) (D i)) (hU : (U : Filter ι) ≤ l) :
    (testAt N d x X Y W T b v u z).Fits (U : Filter ι) p e A B C := by
  refine ⟨hn.mono_left hU,h.positive,h.small,h.gap,?_,?_,?_,
    narrow hX hU,narrow hY hU,fun j => narrow (hT j) hU⟩
  · exact ((hs.and h.outside).mono fun _ hi => hi.1.mono fun _ hy =>
      hi.2 _ hy).filter_mono hU
  · intro t
    simp only [testAt,origin,height,← add_smul]
    apply axis_limit
    have hh := (hx.sub hd).add (Analytic.Walk.rounded
      (tendsto_natCast_atTop_atTop.comp hn) (u+t))
    simpa [Int.cast_add,add_div,add_assoc] using hh.mono_left hU
  simp only [testAt,← Pi.single_neg]
  apply axis_limit
  simpa [neg_div] using hd.neg.mono_left hU

theorem Tube.around (h : Tube l N D b v u z)
    (hn : Tendsto N l atTop)
    (hx : Tendsto (fun i => ((x i + (d i:ℤ) : ℤ):ℝ)/N i) l (𝓝 b))
    (hd : Tendsto (fun i => (d i:ℝ)/N i) l (𝓝 v))
    (hX : Widths l N p A X) (hY : Widths l N e B Y) (hT : ∀ j, Widths l N 3 C (T j))
    (hs : ∀ᶠ i in l, DependsOn (W i) (D i)) (hU : (U : Filter ι) ≤ l)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hF : (testAt N d x X Y W T b v u z).First U) :
    Analytic.Around (Point 2) (Fin 3) (U : Filter ι) (route N d x X Y W) u :=
  (h.fits hn hx hd hX hY hT hs hU).around hb hw hA hB hC hF
    (fun _ => .of_forall fun _ => read_testAt _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
end
