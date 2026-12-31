module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Dyadic.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Dyadic.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Dyadic.Detect
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Price.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Inward approximation with the number of cells controlled by
the cone slope and the loss by the clearance of the marked points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Dyadic

open Set Metric Strong Strong.Opening Mix Cut Real Filter
open Loop.Time
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}

local notation "M" => planeNet G.net

theorem regional [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V)
    (hc : Corner.Circles G) (h₀ : DualAt M ∅) (h : Lift.Tested G.vacuum M)
    (hr : Refined.Rim.Small G) : Regional G := by
  let m : Seamless M := ⟨q.planar,q.circles⟩
  intro β hβ k
  obtain ⟨ε,D,he,hD,hm⟩ := hr
  obtain ⟨C,E,hC,hE,hg⟩ := h (512*number k β)
  obtain ⟨R,hR,hp⟩ := mesh hE he
  have hL := Price.cost_one k hR hC hD
  refine ⟨_,hL,?_⟩
  intro N c d b g hslope hmargin A B hA ha hd hB hD' hi
  let a : Cone g β := ⟨hβ,hslope,hmargin⟩
  have ho : IsOpen (outer c d) := isClosed_closedBall.isOpen_compl
  have hu : M (pool N c d 0) = join (M (bed N c d 0)) (M (outer c d)) :=
    union_net m (bed_open N c d 0) ho
  have hi' : Apart (M A) (M (pool N c d 0)) := q.planar.locality (g.separate le_rfl ha hd)
  have hl : 1 ≤ 1+|log b| := le_add_of_nonneg_right (abs_nonneg _)
  dsimp only
  rw [Price.disk m hc c g.size,← bed_zero g.opened c d,← hu]
  refine ⟨one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hl),
    open_matrix q.planar (planeNet_openLimit G.net) (bed_open N c d 0),
    open_matrix q.planar (planeNet_openLimit G.net) (pool_open N c d 0),
    q.planar.isotone (show bed N c d 0 ⊆ pool N c d 0 from subset_union_left),hi'.symm,?_⟩
  intro Y hY s hs hy F hf hF
  obtain ⟨f⟩ := hp b g.pos s hs d g.size
  have ht := f.pos
  have hb := g.pos
  refine Price.pass q h₀ g.opened hf (Y G.vacuum) (hi'.mono hF le_rfl)
    (lt_min (mul_pos hb ht) (mul_pos hβ ht)) ?_
  intro u hU hN
  have hub := hU.2.trans (min_le_left ..)
  have hua := hU.2.trans (min_le_right ..)
  have hu' : u ≤ b*d := hub.trans (mul_le_mul_of_nonneg_left
    (by linarith only [f.fine,g.budget,ht]) hb.le)
  let v : View g u f.t := ⟨hU.1,hub,ht,f.fine,g.place hU.1.le hu'⟩
  have hj (i : ↥g.cross.points) :
      frameCharge G.vacuum M v.rest (v.window i) (v.piece i) ≤
        ENNReal.ofReal (D*exp (-(Price.loss s))) := by
    rw [v.frame]
    refine (hm _ _ _ _ _ (v.mark i).edge (mul_pos hb g.size) (v.mark i).room
      (mul_pos (by norm_num) ht) f.room _ (v.mark i).shape).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left f.radical hD.le)
  have ha' := one_le_mul_of_one_le_of_one_le hR hl
  have hs' := zero_lt_one.trans_le hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cost_le k hC hD R b) (by positivity))
  refine Price.absorb hs ha' hC hD (norm_nonneg Y) hy ?_
  have hx := (g.separate hU.1.le ha hd).symm
  have hh := hg hA (bed_open N c d u) v.opened hB (hx.mono_left subset_union_left)
    (hx.mono_left sdiff_subset) hN hD' (a.inside v)
    (a.carries ha hd hi ht v.thin f.high hU.1 hua) _ _
    (one_le_mul_of_one_le_of_one_le ha' (one_le_pow₀ hs)) f.test F hf hF Y hY
    (2*exp (4*(2*s)^16)) (by linarith only [hy,exp_pos (4*(2*s)^16)])
  have hcap := v.gain_cost m q.unit hA ha hd hi (by positivity) hj hf hF hY
  unfold gain at hh hcap ⊢
  linarith only [hh,hcap]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Dyadic
end
