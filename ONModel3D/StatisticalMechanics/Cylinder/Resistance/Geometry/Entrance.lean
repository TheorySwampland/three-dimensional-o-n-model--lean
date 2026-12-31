module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Position
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Compare
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Change
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius.Upper
import Mathlib.Tactic

/-! Pay the central displacement using the same route as in the
upper bound for the magnetization. Its origin weight cancels, with
no lower bound needed for any single amplitude in the interior. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry

open Finset

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    {β h s B : ℝ} {H : ℕ} {p : Site →+ T} {x : T → ℝ} {i y : T} {V : Finset T}

local notation "m₀" => Sign.m (Sign.interaction β p) (fun _ => h) x
local notation "M₀" => Sign.M (Sign.interaction β p) (fun _ => h) x

theorem weighted (hβ : 0 < β) (hh : 0 < h) (h₁ : h ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : Real.exp (-s) ≤ M₀ y y)
    (hv : V ⊆ (box (5*H)).image (fun u => i + p u))
    (hq : Sign.Route (fun a b => 0 < Sign.interaction β p a b) i y V)
    (hb : m₀ i ≤ B * Sign.weight x V) (w : T → ℝ) :
    (m₀ i * (w i - w y))^2 ≤ B^2 * Route.charge β (box (5*H)).card *
      (Real.exp (2*s) * Route.energy h p m₀ M₀ w (5*H) i) := by
  have hm := Sign.m_nonneg (Sign.interaction_symm β p) (Sign.interaction_nonneg hβ.le p)
    (fun _ => hh.le) x
  have hM := Sign.M_nonneg (Sign.interaction_symm β p) (Sign.interaction_nonneg hβ.le p)
    (fun _ => hh.le) x
  have he := Route.energy_nonneg hh hm hM p w (5*H) i
  apply charge_le (hm i) hb
  rw [← mul_assoc]
  exact Route.change hβ p hh h₁ hx hx' card_image_le hy hq hv w he
    (fun _ ha _ e => Route.edge_le hβ hh hm hM w ha e)

theorem entrance (hβ : 0 < β) (H : ℕ) (hH : 0 < H) :
    ∃ B > (0:ℝ), ∀ {I : Type} [AddCommGroup I] [Fintype I] [DecidableEq I]
      (p : Site →+ I) (h : ℝ), 0 < h → h ≤ 1 → ∀ x : I → ℝ, 0 ≤ x → x ≤ 1 →
      let m := Sign.m (Sign.interaction β p) (fun _ => h) x
      let M := Sign.M (Sign.interaction β p) (fun _ => h) x
      ∀ i s, Sparse H (values p M i) (Real.exp (-s)) → ∀ w,
        let L := Real.exp (2*s) * Route.energy h p m M w (5*H) i
        m i ≤ B*h ∨ ∃ y, (m i * (w i - w y))^2 ≤ B^2 * Route.charge β (box (5*H)).card * L ∧
          (w y - w (position H p M i))^2 ≤ surface H * L := by
  obtain ⟨A,hA,ha⟩ := Radius.upper hβ (box (5*H)).card
  refine ⟨A+A,add_pos hA hA,?_⟩
  intro I _ _ _ p h hh hu x hx hx' m M i s hb w L
  let X := values p M i
  let n := radius H X
  let f := fun u => i + p u
  let U := (box (n-1)).image f
  have hn : 0 < n := hH.trans_le (mem_Icc.mp (radius_mem H X)).1
  have ht : U ⊆ (box (5*H)).image f := inner_subset p i H X
  have hc := (card_le_card ht).trans card_image_le
  have hxx (j) : |x j| ≤ 1 := by rw [abs_of_nonneg (hx j)]; exact hx' j
  rcases ha p (fun a b => 0 < Sign.interaction β p a b) (fun _ _ e => e) U
    ((shell n).image f) hc (exit p i hn) h hh hu x hxx i (center_mem p i _) with
    hlow | ⟨y,hy,V,hV,hq,hcost⟩
  · exact .inl (hlow.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hA.le) hh.le))
  rcases le_total (Sign.weight x V) h with hw|hw
  · exact .inl (hcost.trans ((mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hw) hA.le).trans_eq (by ring)))
  obtain ⟨u,hup,rfl⟩ := mem_image.mp hy
  have hm : m i ≤ (A+A) * Sign.weight x V :=
    hcost.trans ((mul_le_mul_of_nonneg_left (add_le_add hw le_rfl) hA.le).trans_eq (by ring))
  refine .inr ⟨f u,?_,?_⟩
  · exact weighted hβ hh hu hx hx' (hb.shell_good hH hup) (hV.trans ht) hq hm w
  exact arrival hβ hh hx hx' hH hb w hup

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry
