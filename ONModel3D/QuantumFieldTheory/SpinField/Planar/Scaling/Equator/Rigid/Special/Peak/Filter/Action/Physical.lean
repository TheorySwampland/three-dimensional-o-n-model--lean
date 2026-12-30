module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Action.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Turn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Polarizing the two horizontal axes supplies the missing mixed
commutator. The coordinate order agrees with the turned lattice
plane, with imaginary, real and normal directions in that order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Action

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion Point Translation)
open UniqueCFT.Diamond.Domain (TubeAxis)
open UniqueCFT.Entropy.Pressure (heat)
open Axis.Dilation (Continues along)
open Cone (bracket bracket_apply Direction rise fall upward downward layer_core)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open Equator.Peak.Wall.Width (output)
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : Conjugation H} {l : Flow (Motion H)} {p A B : ℝ → H →L[ℂ] H}
    {x y : H} {a d e : ℝ}
local notation "T" => unitRadial J l p

open Cone (bracket bracket_apply)
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Modular.Inclusion (Ground)
open Thermal.Dose.Transport.Physical (inversion scaling heats)
open Axis.Dilation (Space Speed)
open Equator.Quiet.Level.Corner (Circles)

section Polarization

variable {K : H →L[ℂ] H} {D E F : Pair K} {r : ℝ}

omit [CompleteSpace H] in
theorem lower_combination
    (h : ∀ {d x}, x ∈ layer K d → F.up x = r • (D.up x + E.up x))
    (hx : x ∈ layer K d) : F.down x = r • (D.down x + E.down x) := by
  have hx' : x ∈ layer K (d-1+1) := by rwa [sub_add_cancel]
  have hz : F.down x - r • (D.down x + E.down x) ∈ layer K (d-1) :=
    (layer K _).sub_mem (F.lower hx) ((layer K _).smul_of_tower_mem _
      ((layer K _).add_mem (D.lower hx) (E.lower hx)))
  rw [← sub_eq_zero,← inner_self_eq_zero (𝕜 := ℂ),inner_sub_right,← F.pair hz hx',
    h hz,inner_smul_left_eq_smul,inner_smul_right_eq_smul,inner_add_left,inner_add_right,
    D.pair hz hx',E.pair hz hx',sub_self]

omit [CompleteSpace H] in
theorem polarize (hr : r*r = 1/2)
    (h : ∀ {d x}, x ∈ layer K d → F.up x = r • (D.up x + E.up x))
    (hx : x ∈ layer K d) : bracket D.down E.up x + bracket E.down D.up x = 0 := by
  have hl := F.diag hx
  rw [bracket_apply,h hx,lower_combination h hx,LinearMap.map_smul_of_tower,
    LinearMap.map_smul_of_tower,map_add,map_add,lower_combination h (D.grade hx),
    lower_combination h (E.grade hx),h (D.lower hx),h (E.lower hx),← smul_add,
    ← smul_add,smul_smul,smul_smul,hr] at hl
  have hv : (1/2:ℝ) • ((bracket D.down E.up x + bracket E.down D.up x) +
      bracket D.down D.up x + bracket E.down E.up x) = (2*d:ℝ) • x := by
    rw [← hl]
    simp only [bracket_apply]
    module
  rw [D.diag hx,E.diag hx] at hv
  calc
    _ = (2:ℝ) • ((1/2:ℝ) • ((bracket D.down E.up x + bracket E.down D.up x) +
          (2*d:ℝ) • x + (2*d:ℝ) • x) - (2*d:ℝ) • x) := by module
    _ = 0 := by rw [hv,sub_self,smul_zero]

omit [CompleteSpace H] in
theorem triple (hDE : Compatible D E) (hDF : Compatible D F) (hEF : Compatible E F) :
    ∀ i j : Fin 3, i ≠ j → Compatible (![D,E,F] i) (![D,E,F] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hDE
  · exact hDF
  · exact hDE.symm
  · exact (hij rfl).elim
  · exact hEF
  · exact hDF.symm
  · exact hEF.symm
  · exact (hij rfl).elim

end Polarization

/-- Simultaneous strong derivatives of one radial output. -/
structure Acts (M : Translation H) (J : Conjugation H) (l : Flow (Motion H))
    (p : ℝ → H →L[ℂ] H) (L : Ladder (layer (unitRadial J l p))) : Prop where
  first : ∀ {d x}, x ∈ layer (unitRadial J l p) d → ∀ s > 0,
    Moves M (plane Complex.I) (output J l p s x) (s⁻¹ • output J l p s (L.P d 0 x))
  second : ∀ {d x}, x ∈ layer (unitRadial J l p) d → ∀ s > 0,
    Moves M (plane 1) (output J l p s x) (s⁻¹ • output J l p s (L.P d 1 x))
  normal : ∀ {d x}, x ∈ layer (unitRadial J l p) d → ∀ s > 0,
    HasDerivAt (fun t : ℝ => t^(-d) • output J l p t x)
      (-(s^(-(d+1))) • output J l p s (L.P d 2 x)) s

variable {M : Translation H}

private theorem of_axes (hh : Heats J l p) (hs : Levels T) (D E F : Pair T)
    (hD : Along M J l p (plane Complex.I) D) (hE : Along M J l p (plane 1) E)
    {r : ℝ} (hr : r*r=1/2) (hF : Along M J l p (r • (plane Complex.I + plane 1)) F)
    (hd : Compatible (vertical hh hs) D) (he : Compatible (vertical hh hs) E) :
    ∃ L, Acts M J l p L := by
  have hc : Compatible D E := by
    refine ⟨fun hx => hD.commute hh hE hx,fun hx => ?_⟩
    exact polarize (F := F) hr (fun hv => hD.combination hh hE hF hv) hx
  refine ⟨assemble hs ![D,E,vertical hh hs] (triple hc hd.symm he.symm),?_⟩
  constructor
  · intro d x hx s hs'
    change Moves _ _ _ (s⁻¹ • output J l p s (block hs d D.up x))
    rw [block_self hs _ hx]
    exact hD hx _ hs'
  · intro d x hx s hs'
    change Moves _ _ _ (s⁻¹ • output J l p s (block hs d E.up x))
    rw [block_self hs _ hx]
    exact hE hx _ hs'
  intro d x hx s hs'
  change HasDerivAt _ (-(s^(-(d+1))) • output J l p s (block hs d (vertical hh hs).up x)) _
  rw [block_self hs _ hx]
  exact vertical_read hh hs hx hs'

theorem physical {G : Ground H} {V : ℝ → Motion H} (S : Space G M V) (h : Speed G M)
    (hc : Circles G) (hs : Levels (unitRadial (inversion h) (scaling h) (heat S.clock))) :
    ∃ L, Acts M (inversion h) (scaling h) (heat S.clock) L := by
  have line (θ : ℝ) : ∃ A, Along M (inversion h) (scaling h) (heat S.clock)
      (plane ⟨Real.sin θ,Real.cos θ⟩) A ∧ Compatible (vertical (heats h S) hs) A := by
    obtain ⟨C,D,hC,hD,hdir⟩ := Cone.all_angles S h hc hs θ
    refine ⟨horizontal hdir,?_,vertical_compatible hdir _ _⟩
    rw [← Cone.turned_sub]
    exact fun hx _ ha => horizontal_read hC hD hdir hx ha
  obtain ⟨D,hD,hd⟩ := line 0
  obtain ⟨E,hE,he⟩ := line (Real.pi/2)
  obtain ⟨F,hF,_⟩ := line (Real.pi/4)
  rw [Real.sin_zero,Real.cos_zero,show (⟨0,1⟩ : ℂ) = Complex.I from rfl] at hD
  rw [Real.sin_pi_div_two,Real.cos_pi_div_two,show (⟨1,0⟩ : ℂ) = 1 from rfl] at hE
  let c := Real.sqrt 2/2
  have hv : plane ⟨Real.sin (Real.pi/4),Real.cos (Real.pi/4)⟩ =
      c • (plane Complex.I + plane 1) := by
    ext <;> simp [plane,c,Real.sin_pi_div_four,Real.cos_pi_div_four]
  rw [hv] at hF
  have hh : c*c = 1/2 := by
    unfold c
    rw [div_mul_div_comm,Real.mul_self_sqrt (by norm_num)]
    norm_num
  exact of_axes (heats h S) hs D E F hD hE hh hF hd he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Action
end
