module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Bound
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Mean
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Reading
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Look

/-! At each site both endpoints pay the same function of their own preferred
plane. The ordinary part has a signed mean-share term. The retained shifted
part will cancel it when the conditional expectation is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge

open Set MeasureTheory Real
open Slope (mean gain good)
open Split (base plus minus Box Weight law)

structure Frame (V E : Type) [Fintype E] [DecidableEq V] where
  u : E → V
  v : E → V
  J : E → ℝ
  t : E → ℝ
  d : V → ℝ
  D : ℝ
  C : ℝ
  ℓ : ℝ
  r : ℝ
  K : ℕ
  net : Network u v J D
  box : Box d
  bound : Bound D ℓ C
  hl : 1 < ℓ
  hu : ℓ < 2
  hr : 0 < r
  hr' : r ≤ 1
  hk : D^2 / 2 ≤ K

namespace Frame

variable {V E : Type} [Fintype E] [DecidableEq V] (G : Frame V E)

theorem flip_mem {w : V → ℝ} (hw : w ∈ Icc 0 G.d) : G.d - w ∈ Icc 0 G.d :=
  ⟨sub_nonneg.mpr hw.2, sub_le_self _ hw.1⟩

theorem unit_mem {w : V → ℝ} (hw : w ∈ Icc 0 G.d) : w ∈ Icc 0 1 := ⟨hw.1,hw.2.trans G.box.small⟩

theorem pos : 0 < G.ℓ := one_pos.trans G.hl

variable [Fintype V]

abbrev P := plus G.u G.v G.J G.t G.d
abbrev Q := minus G.u G.v G.J G.t G.d
abbrev M := base G.u G.v G.J G.d
abbrev μ := law G.d G.P
abbrev ν := law G.d G.Q

theorem left : Weight G.d G.P := Split.plus_weight _ _ G.net.strength _ _
theorem right : Weight G.d G.Q := Split.minus_weight _ _ G.net.strength _ _
theorem flat : Weight G.d G.M := Split.base_weight _ _ _ _

/-- One half of the ordinary bound, up to its shared scalar coefficient. -/
def mark (x : V → ℝ) (i : V) : ℝ :=
  x i / G.d i + mean G.d G.M x i - 1 + exp (-G.K)

def basic (x : V → ℝ) (i : V) : ℝ :=
  if G.r ≤ G.d i then G.C * poly G.K * G.d i ^ (-G.ℓ) * G.mark x i else G.C

def kept (x : V → ℝ) (i : V) : ℝ :=
  if G.r ≤ G.d i then good G.u G.v G.J G.t x i G.K else 0

def lost (x : V → ℝ) (i : V) : ℝ := gain G.u G.v G.J G.t x i - G.kept x i

def piece (x : V → ℝ) (i : V) : ℝ := G.basic x i + G.kept x i ^ G.ℓ

def price (k : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  2 * k ^ (1-G.ℓ) * G.piece x i + 2 * G.lost x i

def endpoint (k : ℝ) (x : V → ℝ) := ∑ i, G.price k x i

theorem mark_cont (i : V) : Continuous (fun x => G.mark x i) :=
  ((((continuous_apply i).div_const _).add (Slope.base_mean_cont _ _ _ _ _)).sub
    continuous_const).add continuous_const

theorem basic_cont (i : V) : Continuous (fun x => G.basic x i) := by
  by_cases hi : G.r ≤ G.d i
  · simp only [basic, ite_eq_left hi]
    exact (G.mark_cont _).const_mul _
  · simp only [basic, ite_eq_right hi]
    exact continuous_const

theorem kept_cont (i : V) : Continuous (fun x => G.kept x i) := by
  by_cases hi : G.r ≤ G.d i
  · simp only [kept, ite_eq_left hi]
    exact Slope.continuous_good G.net _ _ _
  · simp only [kept, ite_eq_right hi]
    exact continuous_const

theorem lost_cont (i : V) : Continuous (fun x => G.lost x i) :=
  (Slope.continuous_gain G.net _ _).sub (G.kept_cont _)

theorem piece_cont (i : V) : Continuous (fun x => G.piece x i) :=
  (G.basic_cont _).add ((G.kept_cont _).rpow_const (fun _ => .inr G.pos.le))

theorem price_cont (k : ℝ) (i : V) : Continuous (fun x => G.price k x i) :=
  ((G.piece_cont _).const_mul _).add ((G.lost_cont _).const_mul _)

theorem endpoint_cont (k : ℝ) : Continuous (G.endpoint k) :=
  continuous_finsetSum _ fun i _ => G.price_cont k i

theorem keep {x : V → ℝ} (hx : x ∈ Icc 0 G.d) (i : V) :
    0 ≤ G.kept x i ∧ 0 ≤ G.lost x i := by
  obtain ⟨hl,hu⟩ := Slope.good_bounds G.net G.box G.t hx i G.hk
  unfold lost kept
  split
  · exact ⟨hl,sub_nonneg.mpr hu⟩
  · exact ⟨le_rfl,sub_nonneg.mpr (hl.trans hu)⟩

end Frame

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge
end
