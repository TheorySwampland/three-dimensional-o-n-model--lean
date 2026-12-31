module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Iteration
public import ONModel3D.StatisticalMechanics.Cylinder.Skew.Window

/-! Convert a single posterior moment at width L into any prescribed order
of decay of the transverse kernel. The periods need only contain the working
scale in each direction and have total volume at most the fourth power of L. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open Filter High
open Stiffness.Mark (along vectors spinAction)
open Stiffness.Slab (torusKernel)
open scoped InnerProductSpace

variable {N L B a b d : ℕ+} {k : Fin N} {β δ t : ℝ}

theorem volume_room (hs : Selected.Size B.val L a b d) (hx : (B.val:ℝ)^3 ≤ L.val)
    (hδ : 0 < δ) : Room a b d L.val (lengthScale δ L.val) := by
  have hh := length_le (by exact_mod_cast L.pos : 1 ≤ (L.val:ℝ)) hδ
  refine ⟨hh.trans (Nat.cast_le.mpr hs.la),hh.trans (Nat.cast_le.mpr hs.lb),
    hh.trans (Nat.cast_le.mpr hs.ld),?_⟩
  simp only [Torus,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  have hv : a.val * (b.val * d.val) ≤
      (B.val * L.val) * ((B.val * L.val) * (B.val * L.val)) :=
    Nat.mul_le_mul hs.ua (Nat.mul_le_mul hs.ub hs.ud)
  have he := Nat.cast_le (α := ℝ) |>.mpr hv
  push_cast at he
  exact he.trans (by unfold size; linarith only
    [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (L.val:ℝ)^3)])

theorem double_room (hb : b = L ∨ b = 2*L) (hd : d = L ∨ d = 2*L)
    (hx : (4:ℝ) ≤ L.val) (hδ : 0 < δ) :
    Room L b d L.val (lengthScale δ L.val) := by
  have hl := length_le (by linarith only [hx] : 1 ≤ (L.val:ℝ)) hδ
  have sm {b : ℕ+} (hb : b = L ∨ b = 2*L) : (L.val:ℝ) ≤ b.val := by
    rcases hb with rfl|rfl
    · exact le_rfl
    · rw [Excess.twice_val]; linarith only [hx]
  refine ⟨hl,hl.trans (sm hb),hl.trans (sm hd),(card_torus hb hd).trans ?_⟩
  unfold size
  linarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (L.val:ℝ)^3)]

theorem on_widths (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hk : k ≠ 0)
    (hδ : 0 < δ) (hd : δ < 1) (ht : 0 < t) (P : ℕ) :
    ∃ Q : ℕ, ∀ᶠ L in Shape.widths, ∀ a b d : ℕ+, Room a b d L.val (lengthScale δ L.val) →
      ∀ h : ℝ, (L.val:ℝ)^(-2+δ) ≤ h → h ≤ 1 →
      (∀ v : SpinSpace N, ‖v‖ = 1 → (1:ℝ)/2 ≤ ⟪v,(Direction.north N).val⟫_ℝ →
        ∀ x y : Torus a b d, (L.val:ℝ)^(δ/600) ≤ (separation (y-x) : ℝ) →
          (L.val : ℝ)^Q * LeeYang.mean (spinAction (net a b d β) (High.field N a b d h))
            (fun σ => covariance (net a b d β) (along v (High.field N a b d h))
              (fun i => |along v (vectors σ) i|) x y) ≤ 1) →
      ∀ z : Torus a b d, t * lengthScale δ L.val ≤ (separation z : ℝ) →
        (L.val:ℝ)^P * torusKernel 0 k β h (High.box a b d) z ≤ 1 := by
  obtain ⟨Q,hQ⟩ := long_range hN hβ hk hδ hd ht P
  refine ⟨Q,?_⟩
  filter_upwards [Skew.width_limit.eventually hQ,Skew.width_limit.eventually (radius_far hδ)]
    with L hw hr a b d hroom h hh hh' hp
  apply hw _ _ _ hroom h hh hh'
  intro v hv ht x y he
  have hl : 0 < (L.val:ℝ) := Nat.cast_pos.mpr L.pos
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hp _ hv ht _ _ (hr.trans he)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
