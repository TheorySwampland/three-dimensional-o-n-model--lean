module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Ratio

/-! The periodic pressure estimate prices the two outer extensions and
the inner extension with one prescribed linear error. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch

open Filter StatisticalMechanics
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Matrix.Norms.L2Operator

private theorem price_pair {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ R in Cylinder.Shape.widths, ∀ d a b u v T : ℕ+,
      R ≤ d → d.val ≤ C*R.val → R ≤ a → a.val ≤ C*R.val →
      R ≤ b → b.val ≤ C*R.val → R ≤ u → u.val ≤ C*R.val →
      R ≤ v → v.val ≤ C*R.val → R ≤ T → T.val ≤ C*R.val →
      b ≤ u → b ≤ v → ∀ᶠ n in atTop,
        let w := 2*d+2*a
        ((‖Flat.layer n T w‖^4)^(v.val-b.val) * (‖Flat.layer n T (2*a)‖^4)^(u.val-b.val) *
          (‖Flat.layer n T (2*d)‖^4)^(u.val-b.val) * (Flat.Z n T w (4*b))^2 ≤
          (Flat.Z n T w (2*u+2*v))^2 * Real.exp (ε*R.val)) ∧
        ((‖Flat.layer n T w‖^4)^(v.val-b.val) * (‖Flat.layer n T (2*a)‖^4)^(u.val-b.val) *
          Real.exp (8*(d.val:ℝ)*((u.val-b.val : ℕ):ℝ)*T.val*Flat.pressure) *
          (Flat.Z n T w (4*b))^2 ≤ (Flat.Z n T w (2*u+2*v))^2 * Real.exp (ε*R.val)) := by
  let C' := 4*C+1
  let δ := ε/(4+12*C)
  have hC' : 0 < C' := by dsimp [C']; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [Thermal.periodic hC' hδ] with R hR d a b u v T hd hd' ha ha' hb hb'
    hu hu' hv hv' hT hT' hbu hbv
  have hRpos : 0 < (R.val : ℝ) := Nat.cast_pos.mpr R.pos
  have hr' : (R.val : ℝ) ≤ C'*R.val := by dsimp [C']; nlinarith only [hC,hRpos]
  have hT'' : (T.val : ℝ) ≤ C'*R.val := by
    have hc : C ≤ C' := by dsimp [C']; linarith
    exact hT'.trans (mul_le_mul_of_nonneg_right hc hRpos.le)
  have scale (k x : ℕ+) (hk : k.val ≤ 4) (hx : R ≤ x) (hx' : (x.val : ℝ) ≤ C*R.val) :
      R ≤ k*x ∧ ((k*x : ℕ+).val : ℝ) ≤ C'*R.val := by
    constructor
    · change R.val ≤ k.val*x.val
      exact (show R.val ≤ x.val from hx).trans (by
        have hk₁ : 1 ≤ k.val := k.pos
        simpa only [one_mul] using Nat.mul_le_mul_right x.val hk₁)
    have hk' : (k.val : ℝ) ≤ 4 := by exact_mod_cast hk
    change ((k.val*x.val : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    calc
      _ ≤ 4*(x.val : ℝ) := mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg _)
      _ ≤ _ := by dsimp [C']; nlinarith only [hx',hRpos]
  have span (x y : ℕ+) (hx : R ≤ x)
      (hx' : (x.val : ℝ) ≤ C*R.val) (hy' : (y.val : ℝ) ≤ C*R.val) :
      R ≤ 2*x+2*y ∧ ((2*x+2*y : ℕ+).val : ℝ) ≤ C'*R.val := by
    constructor
    · change R.val ≤ 2*x.val+2*y.val
      change R.val ≤ x.val at hx
      omega
    change ((2*x.val+2*y.val : ℕ) : ℝ) ≤ _
    push_cast
    dsimp [C']
    nlinarith only [hx',hy',hRpos]
  let w := 2*d+2*a
  have hw := span d a hd hd' ha'
  have ha₂ := scale 2 a (by decide) ha ha'
  have hd₂ := scale 2 d (by decide) hd hd'
  have hb₄ := scale 4 b (by decide) hb hb'
  have huv := span u v hu hu' hv'
  filter_upwards [hR R T w le_rfl hT hw.1 hr' hT'' hw.2,
    hR R T (2*a) le_rfl hT ha₂.1 hr' hT'' ha₂.2,
    hR R T (2*d) le_rfl hT hd₂.1 hr' hT'' hd₂.2,
    hR T w (4*b) hT hw.1 hb₄.1 hT'' hw.2 hb₄.2,
    hR T w (2*u+2*v) hT hw.1 huv.1 hT'' hw.2 huv.2] with n hwN haN hdN hbN huvN
  have layer_log (x : ℕ+)
      (hp : |Real.log (Flat.Z n R T x) - (T.val:ℝ)*x.val*R.val*Flat.pressure| ≤ δ*R.val)
      (ht : 0 ≤ Real.log (Flat.Z n R T x)-R.val*Real.log ‖Flat.layer n T x‖) :
      Real.log ‖Flat.layer n T x‖ ≤ (T.val:ℝ)*x.val*Flat.pressure+δ := by
    apply (mul_le_mul_iff_of_pos_left hRpos).mp
    nlinarith only [(abs_le.mp hp).2,ht]
  have hW := layer_log w hwN.1 hwN.2.1
  have hA := layer_log (2*a) haN.1 haN.2.1
  have hD := layer_log (2*d) hdN.1 hdN.2.1
  have hshort : Real.log (Flat.Z n T w (4*b)) ≤
      (T.val:ℝ)*w.val*(4*b : ℕ+).val*Flat.pressure+δ*R.val := by
    nlinarith only [(abs_le.mp hbN.1).2]
  have hlong : (T.val:ℝ)*w.val*(2*u+2*v : ℕ+).val*Flat.pressure-δ*R.val ≤
      Real.log (Flat.Z n T w (2*u+2*v)) := by nlinarith only [(abs_le.mp huvN.1).1]
  have hwc : (w.val:ℝ) = 2*(d.val:ℝ)+2*(a.val:ℝ) := by
    change ((2*d.val+2*a.val : ℕ):ℝ) = _
    push_cast
    rfl
  have hac : ((2*a : ℕ+).val:ℝ) = 2*(a.val:ℝ) := by
    change ((2*a.val : ℕ):ℝ) = _
    exact Nat.cast_mul _ _
  have hdc : ((2*d : ℕ+).val:ℝ) = 2*(d.val:ℝ) := by
    change ((2*d.val : ℕ):ℝ) = _
    exact Nat.cast_mul _ _
  have hbc : ((4*b : ℕ+).val:ℝ) = 4*(b.val:ℝ) := by
    change ((4*b.val : ℕ):ℝ) = _
    exact Nat.cast_mul _ _
  have huv' : ((2*u+2*v : ℕ+).val:ℝ) = 2*(u.val:ℝ)+2*(v.val:ℝ) := by
    change ((2*u.val+2*v.val : ℕ):ℝ) = _
    push_cast
    rfl
  rw [hwc] at hW hshort hlong
  rw [hac] at hA
  rw [hdc] at hD
  rw [hbc] at hshort
  rw [huv'] at hlong
  have huB : ((u.val-b.val : ℕ):ℝ) ≤ C*R.val :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hu'
  have hvB : ((v.val-b.val : ℕ):ℝ) ≤ C*R.val :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hv'
  have hBudget :
      4*((v.val-b.val : ℕ):ℝ)*δ + 8*((u.val-b.val : ℕ):ℝ)*δ + 4*(δ*R.val) ≤ ε*R.val := by
    calc
      _ ≤ 4*(C*R.val)*δ + 8*(C*R.val)*δ + 4*(δ*R.val) := by gcongr
      _ = ((4+12*C)*δ)*R.val := by ring
      _ = _ := by
        dsimp only [δ]
        rw [mul_comm (4+12*C), div_mul_cancel₀ _ (by positivity)]
  have hfactor (z : ℝ) (hz : 0 < z) (hz' : Real.log z ≤ (T.val:ℝ)*(2*(d.val:ℝ))*Flat.pressure+δ) :
      (‖Flat.layer n T w‖^4)^(v.val-b.val) * (‖Flat.layer n T (2*a)‖^4)^(u.val-b.val) *
        (z^4)^(u.val-b.val) * (Flat.Z n T w (4*b))^2 ≤
        (Flat.Z n T w (2*u+2*v))^2 * Real.exp (ε*R.val) :=
    (ratio (show b.val ≤ u.val from hbu) (show b.val ≤ v.val from hbv)
      (Flat.layer_norm_pos ..) (Flat.layer_norm_pos ..) hz (Flat.Z_pos ..) (Flat.Z_pos ..)
      hW hA hz' hshort hlong).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hBudget) (sq_nonneg _))
  refine ⟨hfactor _ (Flat.layer_norm_pos ..) hD,?_⟩
  have hout := hfactor (Real.exp ((T.val:ℝ)*(2*(d.val:ℝ))*Flat.pressure)) (Real.exp_pos _)
    (by rw [Real.log_exp]; exact le_add_of_nonneg_right hδ.le)
  have hexp :
      (Real.exp ((T.val:ℝ)*(2*(d.val:ℝ))*Flat.pressure)^4)^(u.val-b.val) =
        Real.exp (8*(d.val:ℝ)*((u.val-b.val : ℕ):ℝ)*T.val*Flat.pressure) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simpa only [hexp] using hout

theorem price {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ R in Cylinder.Shape.widths, ∀ d a b u v T : ℕ+,
      R ≤ d → d.val ≤ C*R.val → R ≤ a → a.val ≤ C*R.val →
      R ≤ b → b.val ≤ C*R.val → R ≤ u → u.val ≤ C*R.val →
      R ≤ v → v.val ≤ C*R.val → R ≤ T → T.val ≤ C*R.val →
      b ≤ u → b ≤ v → ∀ᶠ n in atTop,
        let w := 2*d+2*a
        (‖Flat.layer n T w‖^4)^(v.val-b.val) * (‖Flat.layer n T (2*a)‖^4)^(u.val-b.val) *
          (‖Flat.layer n T (2*d)‖^4)^(u.val-b.val) * (Flat.Z n T w (4*b))^2 ≤
          (Flat.Z n T w (2*u+2*v))^2 * Real.exp (ε*R.val) := by
  filter_upwards [price_pair hC hε] with R hR d a b u v T hd hd' ha ha' hb hb'
    hu hu' hv hv' hT hT' hbu hbv
  exact (hR d a b u v T hd hd' ha ha' hb hb' hu hu' hv hv' hT hT' hbu hbv).mono fun _ h => h.1

theorem price_outer {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ R in Cylinder.Shape.widths, ∀ d a b u v T : ℕ+,
      R ≤ d → d.val ≤ C*R.val → R ≤ a → a.val ≤ C*R.val →
      R ≤ b → b.val ≤ C*R.val → R ≤ u → u.val ≤ C*R.val →
      R ≤ v → v.val ≤ C*R.val → R ≤ T → T.val ≤ C*R.val →
      b ≤ u → b ≤ v → ∀ᶠ n in atTop,
        let w := 2*d+2*a
        (‖Flat.layer n T w‖^4)^(v.val-b.val) * (‖Flat.layer n T (2*a)‖^4)^(u.val-b.val) *
          Real.exp (8*(d.val:ℝ)*((u.val-b.val : ℕ):ℝ)*T.val*Flat.pressure) *
          (Flat.Z n T w (4*b))^2 ≤ (Flat.Z n T w (2*u+2*v))^2 * Real.exp (ε*R.val) := by
  filter_upwards [price_pair hC hε] with R hR d a b u v T hd hd' ha ha' hb hb'
    hu hu' hv hv' hT hT' hbu hbv
  exact (hR d a b u v T hd hd' ha ha' hb hb' hu hu' hv hv' hT hT' hbu hbv).mono fun _ h => h.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch
end
